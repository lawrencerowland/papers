import CompareHues
import ThroughLamp
/-! An infinite clique gives a compact carrying set with exactly the selected palette. No further points are needed. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

theorem strong_copies (u : Tag) (k N : ℕ) :
    Often (fun t => 0 < t ∧ N ≤ t ∧ p k ∣ t ∧ (¬p (k+1) ∣ t) ∧ ¬slot t ∧
      ∀ i < p k, readAt k (reel u (t+i)) = readAt k (reel u i)) := by
  obtain ⟨m,r⟩ := repeats_hue u u 0 k
  refine ⟨N+m,fun n => ?_⟩
  obtain ⟨t,h,b,y,d,w,u,e⟩ := r (n+N)
  exact ⟨t,by omega,by omega,y,by omega,d,w,u,fun i q => by rw [e i q,plain]⟩

def timed (B : Bank) (K : Set State) :=
  IsClosed K ∧ K.Nonempty ∧ ∀ V : Set State, IsOpen V → K ⊆ V → ∀ n,
    Often (fun t => t ∈ Chorus.move step (start B) K V ∧ p n ∣ t ∧ ¬slot t)

theorem schedule_carries {K : Set State} (h : timed B K) : Chorus.carries step (start B) K :=
  ⟨h.1,h.2.1,fun V o d => (h.2.2 V o d 0).weaken fun _ a => a.1⟩

theorem timed_palette (bb : B = A ∨ U = univ) (h : certified A s i) (e : z ∈ U) (c : IsCompact U)
    (m : ∀ k, ∃ M, ∀ l ≥ M, ∃ x ∈ U, take k (z - request (lit A s z) l) = take k x) :
    timed B (friend A s z '' U) := by
  have q := c.image (home_colour A s z)
  refine ⟨q.isClosed,⟨_,z,e,rfl⟩,fun V o r n => ?_⟩
  obtain ⟨l,t⟩ := precision_all q o r
  let k := l+n
  have w : ∀ y ∈ friend A s z '' U, ∀ x : State, fit k x.val y.val → x ∈ V :=
    fun y j x d => t y j x (fit_mono d (Nat.le_add_right _ _))
  let V' := {y | ∃ x ∈ U, take k y = take k x}
  have d : B = A ∨ V' = univ := bb.imp_right fun q => by
    rw [show V' = {y | ∃ x ∈ U, take k y = take k x} from rfl,q]
    exact eq_univ_of_forall fun y => ⟨y,mem_univ _,rfl⟩
  obtain ⟨N,twin⟩ := eventually_twin d h (show z ∈ V' from ⟨z,e,rfl⟩) k (m k)
  apply (strong_copies (lit A s z) k N).weaken
  rintro t ⟨p',l,d,u,a,b⟩
  refine ⟨⟨p',?_,?_⟩,dvd_trans (divides (Nat.le_add_left n _)) d,a⟩
  · obtain ⟨x,⟨c,j,p⟩,v⟩ := twin t l d u
    refine w _ (mem_image_of_mem _ j) _ (fun a m => ?_)
    rw [ahead,shift]
    change readAt k (reel (dark B) (t+a)) = readAt k (turn 0 (c-z) (reel (lit A s z) a))
    have g := m.trans (grows k)
    rw [v a g]
    exact preserve (b _ g) (by rw [map_sub,map_sub,p])
  · rintro _ ⟨c,j,rfl⟩
    refine w _ (mem_image_of_mem _ j) _ (fun a m => ?_)
    rw [ahead,shift]
    exact preserve (b a (m.trans (grows k))) (b:=0) (f:=c-z) rfl

theorem carry_across (bb : B = A ∨ U = univ) (h : certified A s i) (e : z ∈ U) (c : IsCompact U)
    (m : ∀ k, ∃ M, ∀ l ≥ M, ∃ x ∈ U, take k (z - request (lit A s z) l) = take k x) :
    Chorus.carries step (start B) (friend A s z '' U) :=
  schedule_carries (timed_palette bb h e c m)

theorem carry_palette (h : certified A s i) (e : z ∈ U) (c : IsCompact U)
    (m : ∀ k, ∃ M, ∀ l ≥ M, ∃ x ∈ U, take k (z - request (lit A s z) l) = take k x) :
    Chorus.carries step (start A) (friend A s z '' U) :=
  carry_across (Or.inl rfl) h e c m

theorem carry (h : certified A s i) (e : z ∈ challenge i) :
    Chorus.carries step (start A) (friend A s z '' challenge i) :=
  carry_palette h e (compact_challenge _) fun _ => ⟨0,fun l _ => ⟨_,use_chart h.1 e A l,rfl⟩⟩

theorem colour_image (A : Bank) (s : Word) (z : Hue) (V : Shade) :
    display '' (friend A s z '' V) = V := by
  rw [image_image]
  simp only [reads_back,setOf_mem_eq,image_id']

theorem delivers (r : i ≠ vault) (h : HasClique (A i)) :
    ∃ K ⊆ lamp, Chorus.carries step (start A) K ∧ display '' K = challenge i := by
  obtain ⟨s,q⟩ := code_exists h
  obtain ⟨z,e⟩ := filled i r
  refine ⟨_,?_,carry q e,colour_image A s z _⟩
  rintro _ ⟨g,_,rfl⟩
  exact bright _ _ _ _

theorem all_questions (A : Bank) (o : IsClopen V) (a : ¬HasClique (A vault)) :
    yes A V ↔ V = univ ∨ ∃ i, HasClique (A i) ∧ challenge i ⊆ V := by
  constructor
  · exact fun h => or_iff_not_imp_left.mpr fun d => any_challenge o d h
  rintro (rfl|⟨i,h,b⟩)
  · rw [yes,common];exact lit_days
  obtain ⟨K,u,a,d⟩ := delivers (by rintro rfl;exact a h) h
  rw [←d] at b
  exact Chorus.enough step_cont (filter_open o.2)
    ⟨K,fun x p' => ⟨u p',b (mem_image_of_mem _ p')⟩,a⟩

end
end Lens

#print axioms Lens.strong_copies
#print axioms Lens.schedule_carries
#print axioms Lens.timed_palette
#print axioms Lens.carry_across
#print axioms Lens.carry_palette
#print axioms Lens.carry
#print axioms Lens.colour_image
#print axioms Lens.delivers
#print axioms Lens.all_questions
