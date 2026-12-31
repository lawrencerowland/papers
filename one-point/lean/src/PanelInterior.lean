import PositiveColour
import AvoidFrontiers
/-! At every panel start every regular open subtarget of the lamp admits a simultaneous entry test. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable [Layout] {k l i j a b r n m t : ℕ} {z g h : Hue} {s : Word} {A B : Bank}
variable {u v : Tag} {K U V : Set Tape} {x y : Tape} {P : Inside.Beta} {L : Set Inside.Beta}

theorem visits_interior {D : Dates} (v : Inside.minimalLeft L) (u : P ∈ L)
    (l : ∀ᶠ t : ℕ+ in P, t.val ∈ D) (x : Tape) :
    ∀ᶠ t : ℕ+ in P, nextBit^[t.val] x ∈ interior (alongDays x D) := by
  have k : IsClosed (alongDays x D) := isClosed_closure
  filter_upwards [l,away_frontier continuous_next tape_minimal k.isOpen_compl x v u]
    with t h r
  by_contra d
  apply r
  rw [frontier_compl]
  exact ⟨subset_closure (show nextBit^[t.val] x ∈ alongDays x D from subset_closure ⟨_,h,rfl⟩),d⟩

theorem regular_visits (v : Inside.minimalLeft L) (u : P ∈ L)
    (e : P+P=P) (c : interior (closure U) ⊆ U)
    (w : ∀ᶠ t : ℕ+ in P, MapsTo nextBit^[t.val] (minimalPlan A B s z) (closure U)) :
    ∀ᶠ t : ℕ+ in P, MapsTo nextBit^[t.val] (minimalPlan A B s z) U := by
  let D := {n : ℕ | MapsTo nextBit^[n] (minimalPlan A B s z) (closure U)}
  have f := visits_interior (D:=D) v u w (litTape B s z z)
  filter_upwards [f,Inside.divisibility e (show 0 < 5 by decide)] with t a b
  rintro _ ⟨g,k,rfl⟩
  apply translated_inside B s z z g c (Nat.le_of_dvd t.property b) a
  exact fun n p => p (mem_image_of_mem _ k)

theorem group_near (b : tapeWorks A K) (a : x ∈ K)
    (e : P+P=P) (r : ∀ n, calmTimes n ∈ P)
    (l : travel nextBit P (beginTape A) = x) (d : litTape B s z z = x)
    (v : certified B s i) :
    orbitUpper P (minimalPlan A B s z) := by
  intro V o h
  have q := (plan_irredundant A v z).1.1.isCompact
  obtain ⟨n,W,_,u,c⟩ := tape_near q o h
  apply (uniform_return b a e r l d n).mono
  intro t g
  rintro _ ⟨j,k,rfl⟩
  exact c _ (u _ (mem_image_of_mem _ k)) _ (g j)

theorem panel_inside (h : U ⊆ torch) (c : interior (closure U) ⊆ U)
    (l : x ∈ board) (b : Diary nextBit x U ∈ central) :
    ∃ K ⊆ closure U, irredundant nextBit x K ∧ approaches nextBit K U := by
  obtain ⟨A,rfl⟩ := l
  obtain ⟨Y,i,j,k,S,s,m,y,W,o,v,d⟩ := b
  have a : ∀ t : ℕ, 0 < t → S^[t] y ∈ W → nextBit^[t] (beginTape A) ∈ U :=
    fun t p f => (d _ p f).2
  let K := Chorus.fibre nextBit (beginTape A) S y
  have p : K ⊆ closure U := Chorus.contained isClosed_closure ⟨W,o,v⟩
    (fun _ e g => subset_closure (a _ e g))
  have q : tapeWorks A K :=
    ⟨p.trans (closure_minimal h torch_clopen.1),Chorus.solid continuous_next s m _ _⟩
  obtain ⟨L,v₀,w⟩ := calm_ideal
  obtain ⟨P,u,e,l⟩ := fixed_in_each s m y v₀
  obtain ⟨f,r⟩ := follows_fibre s l (beginTape A)
  obtain ⟨B,s₀,z,n,t,eq,i₀⟩ := calm_anchor q f e (w _ u) rfl r
  have j₀ := group_near q f e (w _ u) rfl eq t
  have h₀ := regular_visits (A:=A) (B:=B) (s:=s₀) (z:=z) v₀ u e c
    ((close_through s l o v _ a).mono (fun _ g _ k => g (i₀ k)))
  refine ⟨_,i₀.trans p,plan_irredundant A t z,?_⟩
  intro V i j
  obtain ⟨t,q',j'⟩ := ((j₀ V i j).and h₀).exists
  exact ⟨t.val,fun _ h => ⟨q' h,j' h⟩⟩

theorem panel_regular (o : IsOpen U) (h : U ⊆ torch)
    (c : interior (closure U) ⊆ U) (l : x ∈ board) :
    (Diary nextBit x U ∈ central ↔ compactEntry nextBit x U) ∧
    (compactEntry nextBit x U ↔
      ∃ K ⊆ closure U, irredundant nextBit x K ∧ approaches nextBit K U) := by
  have a : compactEntry nextBit x U → Diary nextBit x U ∈ central := by
    rintro ⟨_,_,e,f⟩
    exact approach_success continuous_next o e f
  have i : (∃ K ⊆ closure U, irredundant nextBit x K ∧ approaches nextBit K U) →
      compactEntry nextBit x U := by
    rintro ⟨K,b,r,d⟩
    exact ⟨K,b,r.1,d⟩
  exact ⟨⟨fun d => i (panel_inside h c l d),a⟩,fun b => panel_inside h c l (a b),i⟩

end
end Lens

#print axioms Lens.visits_interior
#print axioms Lens.regular_visits
#print axioms Lens.group_near
#print axioms Lens.panel_inside
#print axioms Lens.panel_regular
