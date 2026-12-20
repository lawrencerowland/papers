import Independence
/- A candidate repair. Require that the individual have an essence
   in addition to satisfying Scott's universal NE condition. -/
namespace Boundary
open TheoremIV Restricted
variable {D W : Type} (M : Model D W) (A : Property D W → Prop)

def Strict (x : D) (w : W) :=
  Necessary M A x w ∧ ∃ X, A X ∧ Essence M A X x w

variable (L : Laws M A)

-- If strict NE is admitted, then in a symmetric frame its positivity
-- is exactly local modal collapse for admitted propositions. No finiteness.
theorem price (names : Names A) (sym : B M) (ad : A (Strict M A)) (w : W) :
    M.P (Strict M A) w ↔ Stable M A w := by
  constructor
  · intro p
    obtain ⟨v,r,x,e,s⟩ := possible_instance M A L w _ ad p
    have cv := stable_of_live M A v ⟨x,e,s⟩
    have hw := stays M A L v cv _ ad ⟨x,e,s⟩ w (sym w v r)
    exact stable_of_live M A w hw
  · intro c
    apply Classical.byContradiction
    intro no
    have neg := (L.ax2a w _ ad).mp no
    obtain ⟨v,r,x,e,n⟩ := possible_instance M A L w _ (L.neg _ ad) neg
    have noneHere : ¬ ∃ y, M.E y w ∧ ¬ Strict M A y w := by
      rintro ⟨y,ey,ny⟩
      obtain ⟨ne,ess⟩ := all_live M A L names w c y ey
      exact ny ⟨ne,_,names y,ess⟩
    exact c _ (L.absence _ (L.neg _ ad)) noneHere v r ⟨x,e,n⟩

theorem finite_price (names : Names A) (sym : B M) (ad : A (Strict M A))
    (w : W) (fin : ∃ l : List D, ∀ x, M.E x w → x ∈ l) :
    M.P (Strict M A) w ↔ There M A w :=
  (price M A L names sym ad w).trans (local_collapse M A L sym w fin).symm

-- Strict NE necessarily entails NE. Ax4 makes the proposed replacement
-- for Ax3 at least as strong. No symmetry is needed in this step.
theorem implies_Ax3 (ax4 : ∀ w X Y, A X → A Y → M.P X w →
    Entails M X Y w → M.P Y w)
    (s : A (Strict M A)) (ne : A (Necessary M A))
    (p : ∀ w, M.P (Strict M A) w) (w : W) :
    M.P (Necessary M A) w :=
  ax4 w _ _ s ne (p w) fun _ _ _ _ h => h.1

-- On arbitrary frames, a world where strict NE is positive sees
-- an instance. At that successor stability suffices with a short list.
theorem forward (ad : A (Strict M A)) (fin : LocallyFinite M)
    (w : W) (p : M.P (Strict M A) w) : There M A w := by
  obtain ⟨v,r,x,e,s⟩ := possible_instance M A L w _ ad p
  exact ⟨v,r,(nonvacuity M A L v).mpr
    ⟨short_of_finite M A L v (fin v),x,e,s⟩⟩

-- The two crossed cases separate the assumptions even when Strict is admitted.
open Cylinders
theorem vacuous :
    allows (Strict scene allows) ∧
      ∀ w, scene.P (Necessary scene allows) w ∧ ¬ scene.P (Strict scene allows) w := by
  have no (w : World) : ¬ Strict scene allows () w := by
    rintro ⟨_,p,a,e⟩
    exact empty_ess w p a e
  refine ⟨⟨0,fun x y _ => ⟨fun h => (no x h).elim,fun h => (no y h).elim⟩⟩,?_⟩
  exact fun w => ⟨laws.ax3 w,fun ⟨n,f⟩ => no _ (f _ (quiet n))⟩

theorem strict_insufficient :
    ∃ M : Model Nat Unit, Laws M allProps ∧ B M ∧ Names allProps ∧
      M.P (Strict M allProps) () ∧ ¬ There M allProps () := by
  obtain ⟨M,h,s,a,l,_,n⟩ := many_people
  exact ⟨M,h,s,a,(price M allProps h a s trivial ()).mpr (stable_of_live _ _ _ l),n⟩
end Boundary

#print axioms Boundary.price
#print axioms Boundary.finite_price
#print axioms Boundary.implies_Ax3
#print axioms Boundary.forward
#print axioms Boundary.vacuous
#print axioms Boundary.strict_insufficient

namespace Boundary
open TheoremIV Restricted
variable {D W : Type} (M : Model D W) (A : Property D W → Prop) (L : Laws M A)

-- Under complement decision and persistence, a positive property at a
-- successor was already positive at the starting world.
theorem back (w v : W) (r : M.R w v) (X : Property D W) (a : A X)
    (p : M.P X v) : M.P X w := by
  apply Classical.byContradiction
  intro no
  have n := L.ax2b w _ (L.neg _ a) ((L.ax2a w _ a).mp no) v r
  exact ((L.ax2a v _ a).mpr n) p

theorem reachable_price (names : Names A) (ad : A (Strict M A)) (w : W) :
    M.P (Strict M A) w ↔ ∃ v, M.R w v ∧ Stable M A v := by
  constructor
  · intro h
    obtain ⟨v,r,x,e,s⟩ := possible_instance M A L w _ ad h
    exact ⟨v,r,stable_of_live _ _ _ ⟨x,e,s⟩⟩
  · rintro ⟨v,r,c⟩
    apply back M A L w v r _ ad
    apply Classical.byContradiction
    intro n
    obtain ⟨z,t,x,e,k⟩ := possible_instance M A L v _ (L.neg _ ad) ((L.ax2a v _ ad).mp n)
    have noneHere : ¬ ∃ y, M.E y v ∧ ¬ Strict M A y v := by
      rintro ⟨y,ey,ny⟩
      obtain ⟨ne,ess⟩ := all_live M A L names v c y ey
      exact ny ⟨ne,_,names y,ess⟩
    exact c _ (L.absence _ (L.neg _ ad)) noneHere z t ⟨x,e,k⟩

-- No individual identity properties or symmetry needed. Finiteness is
-- local to the successors of the world where the equivalence is tested.
theorem successor_price (ad : A (Strict M A)) (w : W)
    (fin : ∀ v, M.R w v → ∃ l : List D, ∀ x, M.E x v → x ∈ l) :
    M.P (Strict M A) w ↔ There M A w := by
  constructor
  · intro p
    obtain ⟨v,r,x,e,s⟩ := possible_instance M A L w _ ad p
    exact ⟨v,r,(nonvacuity M A L v).mpr
      ⟨short_of_finite M A L v (fin v r),x,e,s⟩⟩
  · rintro ⟨v,r,x,_,g⟩
    apply back M A L w v r _ ad
    apply (complete_at _ _ L g _ ad).mp
    exact ⟨g _ L.ne (L.ax3 v),_,L.g,g,fun X a h u t y _ gy =>
      gy X a (L.ax2b v X a ((complete_at M A L g X a).mp h) u t)⟩

end Boundary

#print axioms Boundary.reachable_price
#print axioms Boundary.successor_price
