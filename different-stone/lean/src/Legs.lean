import Donors

/- A gain cannot be a constant lamp. Every moving experiment on the
   minimal class sees D. Each of the chosen gains sees the entire palette
   D plus a globally. The gains distinguish all words of the class. -/
open Finset
open scoped Classical BigOperators
namespace Trays
namespace Rigidity
variable {X V : Type*} {q : ℕ} {S F : Finset (X → V)} {D : Finset V}
  {a b : V} {I J : Set X} {x y : X} {w z : X → V}

theorem last_pattern {P Q : Finset (Set X)} (m : P ⊆ Q) (n : Q.card = P.card+1)
    {A B : Set X} (a1 : A ∈ Q) (a0 : A ∉ P) (b1 : B ∈ Q) (b0 : B ∉ P) : A = B := by
  have e := eq_of_subset_of_card_le (insert_subset a1 m) (by rw [card_insert_of_not_mem a0,n])
  rw [←e] at b1
  exact ((mem_insert.mp b1).resolve_right b0).symm

variable (s : Split q S F a I)

theorem Split.last (v : Varies F b) (hw : w ∈ S) (hz : z ∈ S)
    (u : places b w ∉ patterns b F) (r : places b z ∉ patterns b F) :
    places b w = places b z := by
  have sub : patterns b F ⊆ patterns b S :=
    image_subset_image (show F ⊆ S from fun _ h => (s.sub h).1)
  have vs : Varies S b := lt_of_lt_of_le v (card_le_card sub)
  exact last_pattern sub (by rw [s.t.pattern_count vs,s.fine.pattern_count v]; have := s.two; omega)
    (mem_image_of_mem _ hw) u (mem_image_of_mem _ hz) r

theorem Split.moving (uni : Uniform F D) (n : D.card = q) (j : Other S a I) :
    Moves F (s.r j) := by
  by_contra fix
  have k := s.key uni n
  obtain ⟨w,hw⟩ := s.fine.ne
  let b := w (s.r j)
  have db : b ∈ D := s.label k hw j
  have here (z) (hz : z ∈ F) : z (s.r j) = b := fixed fix hz hw
  obtain ⟨x,mx⟩ := diff_here s.fine.two
  have hit : b ∈ seen F x := by rw [uni x mx]; exact db
  have vb := change_at mx hit
  obtain ⟨p,hp,ep⟩ := mem_seen.mp hit
  obtain ⟨d,hd,ne⟩ := exists_mem_ne (moves_iff.mp mx) b
  obtain ⟨r,hr,rfl⟩ := mem_seen.mp hd
  obtain ⟨c,hc,ab,exc⟩ := exclusive n s.two k.out db
  obtain ⟨z,hz,ez⟩ := s.force k hp j hc (ab.trans (congrArg c (here _ hp).symm))
  obtain ⟨v,hv,ev⟩ := s.force k hr j hc (ab.trans (congrArg c (here _ hr).symm))
  have outside (y) (hy : y ∈ part a j.val S) : places b y ∉ patterns b F := by
    intro hm
    obtain ⟨z',hz',e⟩ := mem_image.mp hm
    have e' := (at_place e (s.r j)).mp (here z' hz')
    exact k.out (by rw [←s.at_gain hy,e']; exact db)
  have same := s.last vb (mem_filter.mp hz).1 (mem_filter.mp hv).1
    (outside _ hz) (outside _ hv)
  have e : c (z x) = c b := (ez x).trans (congrArg c ep)
  have ne' : c (v x) ≠ c b := fun e' =>
    ne (hc (uni.val mx hr) db ((ev x).symm.trans e'))
  apply ne'
  rcases exc _ e with za | zb
  · have s' : v x = a :=
      (at_place ((mem_filter.mp hz).2.trans (mem_filter.mp hv).2.symm) x).mp za
    rw [s',ab]
  · rw [(at_place same x).mp zb]

theorem Split.full (uni : Uniform F D) (n : D.card = q) (j : Other S a I) :
    seen S (s.r j) = insert a D := by
  have ad := (s.key uni n).out
  obtain ⟨z,hz⟩ := part_ne (mem_erase.mp j.property).2
  symm
  apply eq_of_subset_of_card_le
  · apply insert_subset (mem_seen.mpr ⟨z,(mem_filter.mp hz).1,s.at_gain hz⟩)
    rw [←uni _ (s.moving uni n j)]
    exact image_subset_image (show F ⊆ S from fun _ h => (s.sub h).1)
  · rw [card_insert_of_not_mem ad,n]
    exact width s.t _

theorem Split.agree (uni : Uniform F D) (n : D.card = q) (hw : w ∈ F)
    (hz : z ∈ F) (eq : ∀ j, w (s.r j) = z (s.r j)) : w = z := by
  have blocks := tight_blocks s.fine uni (n.trans (by have := s.two; omega))
  funext x
  by_cases v : Moves F x
  · obtain ⟨j,m⟩ := s.onto (s.key uni n) hw (uni.val v hw)
    exact m.symm.trans ((eq j).trans (blocks _ _ (s.moving uni n j) v _ hw m _ hz))
  · exact fixed v hw hz

def Leg (s : Split q S F a I) (j : Other S a I) (w z : X → V) : Prop :=
  ∀ i, i ≠ j → z (s.r i) = w (s.r i)

theorem Split.leg_of_match (uni : Uniform F D) (n : D.card = q) (hw : w ∈ F)
    (j : Other S a I) (hz : z ∈ part a j.val S) {c : V → Fin q}
    (hc : Set.InjOn c ↑D) (e : c a = c (w (s.r j)))
    (m : ∀ x, c (z x) = c (w x)) : Leg s j w z := by
  have k := s.key uni n
  intro i ne
  have allowed := seen_mem (mem_filter.mp hz).1 (s.r i)
  rw [s.full uni n i] at allowed
  rcases mem_insert.mp allowed with za|zd
  · exact False.elim (ne (s.unique k hw
      (hc (s.label k hw i) (s.label k hw j)
        ((m _).symm.trans ((congrArg c za).trans e)))))
  exact hc zd (s.label k hw i) (m _)

theorem Split.legs (uni : Uniform F D) (n : D.card = q) (hw : w ∈ F)
    (j : Other S a I) : ∃ z ∈ part a j.val S, Leg s j w z := by
  have k := s.key uni n
  obtain ⟨_,hc,e⟩ := merged k.size k.out (s.label k hw j)
  obtain ⟨z,hz,m⟩ := s.force k hw j hc e
  exact ⟨z,hz,s.leg_of_match uni n hw j hz hc e m⟩

theorem Split.left_unique (uni : Uniform F D) (n : D.card = q) {v : X → V}
    {j : Other S a I} (hw : w ∈ F) (hv : v ∈ F)
    (l : Leg s j w z) (r : Leg s j v z) : w = v := by
  have k := s.key uni n
  have same (i) (ne : i ≠ j) : w (s.r i) = v (s.r i) := (l i ne).symm.trans (r i ne)
  apply s.agree uni n hw hv
  intro i
  by_cases hi : i = j
  · subst i
    obtain ⟨b,e⟩ := s.onto k hv (s.label k hw j)
    by_cases y : b = j
    · subst b
      exact e.symm
    exact (y (s.unique k hw ((same b y).trans e))).elim
  exact same i hi

/-- Two equally large finite sets and a left-unique total relation. -/
theorem matching {R : (X → V) → (X → V) → Prop}
    (n : S.card = F.card) (total : ∀ w ∈ F, ∃ z ∈ S, R w z)
    (one : ∀ w ∈ F, ∀ v ∈ F, ∀ z, R w z → R v z → w = v) :
    (∀ z ∈ S, ∃ w ∈ F, R w z) ∧
    ∀ w ∈ F, ∀ u ∈ S, ∀ v ∈ S, R w u → R w v → u = v := by
  let f : ↥F → ↥S := fun w =>
    ⟨Classical.choose (total w w.property),(Classical.choose_spec (total w w.property)).1⟩
  have link (w : ↥F) : R w (f w) := (Classical.choose_spec (total w w.property)).2
  have inj : Function.Injective f := by
    intro w v e
    apply Subtype.ext
    exact one w w.property v v.property (f v) (by rw [←e]; exact link w) (link v)
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,n]⟩).2
  have forced (w : ↥F) (z : ↥S) (r : R w z) : f w = z := by
    obtain ⟨v,rfl⟩ := sur z
    have eq : w = v := Subtype.ext (one w w.property v v.property _ r (link v))
    rw [eq]
  constructor
  · intro z hz
    obtain ⟨w,e⟩ := sur ⟨z,hz⟩
    exact ⟨w,w.property,by have h := link w; rw [e] at h; exact h⟩
  · intro w hw u hu v hv l r
    exact congrArg Subtype.val ((forced ⟨w,hw⟩ ⟨u,hu⟩ l).symm.trans
      (forced ⟨w,hw⟩ ⟨v,hv⟩ r))

def Coupled (a b : V) (w z : X → V) : Prop :=
  ∀ x, z x = w x ∨ (z x = a ∧ w x = b) ∨ (z x = b ∧ w x = a)

theorem Split.coupling (uni : Uniform F D) (n : D.card = q)
    {j : Other S a I} (hw : w ∈ F) (hz : z ∈ part a j.val S) (l : Leg s j w z) :
    Coupled a (w (s.r j)) w z := by
  have k := s.key uni n
  have one := (matching (s.other_size j) (fun _ hw => s.legs uni n hw j)
    (fun _ hw _ hv _ => s.left_unique uni n hw hv)).2
  intro x
  apply force_pair n s.two k.out (s.label k hw j)
  intro c hc e
  obtain ⟨u,hu,m⟩ := s.force k hw j hc e
  have eq := one w hw z hz u hu l (s.leg_of_match uni n hw j hu hc e m)
  rw [eq]
  exact m x

theorem Split.back (uni : Uniform F D) (n : D.card = q)
    {j : Other S a I} (hz : z ∈ part a j.val S) : ∃ w ∈ F, Leg s j w z := by
  exact (matching (s.other_size j) (fun _ hw => s.legs uni n hw j)
    (fun _ hw _ hv _ => s.left_unique uni n hw hv)).1 z hz

end Rigidity
end Trays

#print axioms Trays.Rigidity.last_pattern
#print axioms Trays.Rigidity.Split.last
#print axioms Trays.Rigidity.Split.moving
#print axioms Trays.Rigidity.Split.full
#print axioms Trays.Rigidity.Split.agree
#print axioms Trays.Rigidity.Split.leg_of_match
#print axioms Trays.Rigidity.Split.legs
#print axioms Trays.Rigidity.Split.left_unique
#print axioms Trays.Rigidity.matching
#print axioms Trays.Rigidity.Split.coupling
#print axioms Trays.Rigidity.Split.back
