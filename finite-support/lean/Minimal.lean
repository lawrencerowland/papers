import Price
/- A smaller proof isolates exactly what the price argument uses.
   Assume closure under ordinary property formation. Of the positivity
   assumptions it suffices that ONE of S, not S is positive, and that
   either of these, if positive, is possibly exemplified. -/
namespace Boundary
open TheoremIV Restricted
variable {D W : Type} (M : Model D W) (A : Property D W → Prop)

structure Closure : Prop where
  names : Names A
  neg : ∀ X, A X → A (fun x v => ¬ X x v)
  meet : ∀ X Y, A X → A Y → A (fun x v => X x v ∧ Y x v)
  absence : ∀ X, A X → A (absent M X)

theorem minimal (C : Closure M A) (sym : B M) (ad : A (Strict M A)) (w : W)
    (decision : M.P (Strict M A) w ∨ M.P (fun x v => ¬ Strict M A x v) w)
    (yes : M.P (Strict M A) w → ∃ v, M.R w v ∧ Live M A v)
    (no : M.P (fun x v => ¬ Strict M A x v) w →
      ∃ v, M.R w v ∧ ∃ x, M.E x v ∧ ¬ Strict M A x v) :
    M.P (Strict M A) w ↔ Stable M A w := by
  have keep (u : W) (s : Stable M A u) (X : Property D W) (a : A X)
      (h : ∃ x, M.E x u ∧ X x u) (v : W) (r : M.R u v) : ∃ x, M.E x v ∧ X x v := by
    apply Classical.byContradiction
    exact s (fun z => ¬¬ ∃ x, M.E x z ∧ X x z)
      (C.neg _ (C.absence _ a)) (fun n => n h) v r
  constructor
  · intro p
    obtain ⟨v,r,h⟩ := yes p
    exact stable_of_live M A w (keep v (stable_of_live M A v h) _ ad h w (sym w v r))
  · intro c
    rcases decision with p | n
    · exact p
    obtain ⟨v,r,x,e,h⟩ := no n
    have noneHere : ¬ ∃ y, M.E y w ∧ ¬ Strict M A y w := by
      rintro ⟨y,ey,nh⟩
      apply nh
      refine ⟨fun X a es => keep w c X a ⟨y,ey,es.1⟩,_,C.names y,rfl,?_⟩
      intro Y a hy u t z ez eq
      apply Classical.byContradiction
      intro nz
      have miss : ¬ ∃ b, M.E b w ∧ (b = y ∧ ¬ Y b w) := by
        rintro ⟨b,_,rfl,nb⟩
        exact nb hy
      exact c _ (C.absence _ (C.meet _ _ (C.names y) (C.neg _ a))) miss u t ⟨z,ez,eq,nz⟩
    exact (c _ (C.absence _ (C.neg _ ad)) noneHere v r ⟨x,e,h⟩).elim

-- No use of conjunction positivity, persistence, Ax3, or finiteness.
theorem weak_price (C : Closure M A) (sym : B M) (ad : A (Strict M A)) (w : W)
    (a2 : ∀ X, A X → (¬ M.P X w ↔ M.P (fun x v => ¬ X x v) w))
    (a4 : ∀ X Y, A X → A Y → M.P X w → Entails M X Y w → M.P Y w) :
    M.P (Strict M A) w ↔ Stable M A w := by
  have can (X : Property D W) (a : A X) (p : M.P X w) :
      ∃ v, M.R w v ∧ ∃ x, M.E x v ∧ X x v := by
    apply Classical.byContradiction
    intro h
    apply (a2 X a).mpr _ p
    exact a4 X _ a (C.neg _ a) p fun v r x e t _ => h ⟨v,r,x,e,t⟩
  have d := Classical.em (M.P (Strict M A) w)
  exact minimal M A C sym ad w (d.imp id (a2 _ ad).mp) (can _ ad) (can _ (C.neg _ ad))

end Boundary
#print axioms Boundary.minimal
#print axioms Boundary.weak_price
