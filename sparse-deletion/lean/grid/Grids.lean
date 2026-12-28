import Arrays
import AllOrders
import Mathlib.Data.Fintype.Sum
open Function Set
open scoped BigOperators Classical
noncomputable section
namespace FiniteSums
variable {I J K X Y : Type} [Fintype I] [Fintype J] [Fintype K]
variable [AddCommMonoid X] [AddCommMonoid Y]
variable {P Q : X → Prop} {r m n k : ℕ} {A B : Set ℕ} {δ ε : ℝ}

/- These coordinates confine the polynomial assumptions to finite grids. -/
def grid (X : Type) [AddCommMonoid X] :=
  ∃ (I : Type) (_ : Fintype I) (e : X ≃ (I → ℕ)), ∀ x y, e (x+y) = e x + e y

theorem grid.pi (I : Type) [Fintype I] (h : grid X) : grid (I → X) := by
  obtain ⟨J,ft,e,p⟩ := h
  refine ⟨I × J,inferInstance, (Equiv.arrowCongr (Equiv.refl I) e).trans
    (Equiv.curry I J ℕ).symm, ?_⟩
  intro x y
  exact funext fun ij => congrFun (p (x ij.1) (y ij.1)) ij.2

theorem grid.prod (h : grid X) (w : grid Y) : grid (X × Y) := by
  obtain ⟨I,_,e,p⟩ := h
  obtain ⟨J,_,f,d⟩ := w
  refine ⟨I ⊕ J,inferInstance,(e.prodCongr f).trans
    (Equiv.sumArrowEquivProdArrow I J ℕ).symm,?_⟩
  intro x y
  funext i
  cases i with
  | inl i => exact congrFun (p x.1 y.1) i
  | inr j => exact congrFun (d x.2 y.2) j

theorem grid.nat : grid ℕ :=
  ⟨Unit,inferInstance,⟨fun x _ => x,fun v => v (),fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩

theorem grid.vec (r : ℕ) : grid (Vec r) := ⟨Fin r,inferInstance,Equiv.refl _,fun _ _ => rfl⟩

theorem piles.change {v : I → X} (h : piles P v) (e : J ≃ I) :
    piles P (fun j => v (e j)) := by
  intro s d
  have b := h (s.image e) (d.image e)
  rwa [Finset.sum_image (fun i _ j _ hij => e.injective hij)] at b

theorem manySums.mk
    (h : ∀ r : ℕ, 0 < r → FiniteSums.often (piles (I:=Fin r) P)) : manySums P := by
  intro I _ _
  let e := Fintype.equivFin I
  have d := h (Fintype.card I) Fintype.card_pos
  apply d.push (fun z j => z (e j)) (fun _ _ => rfl)
  · exact fun v => ⟨fun i => v (e.symm i),funext fun j => by simp⟩
  exact fun v k => k.change e

theorem manySums_nat : manySums (fun n => n ∈ A) ↔ abundant A := by
  constructor
  · intro h r
    exact often_box.mp ((h (Fin (r+1))).mono (fun _ p => pile_pick.mp p))
  intro h
  apply manySums.mk
  rintro (_|r) d
  · omega
  exact (often_box.mpr (h r)).mono (fun _ p => pile_pick.mpr p)

theorem every_grid (X : Type) [AddCommMonoid X] : manySums (fun _ : X => True) := by
  intro I _ _
  refine ⟨1,zero_lt_one,?_⟩
  intro J _ _ u
  exact ⟨0,le_mean fun j => (yes (show piles (fun _ : X => True) (0 + u j)
    from fun _ _ => trivial)).ge⟩


end FiniteSums

#print axioms FiniteSums.grid.pi
#print axioms FiniteSums.grid.prod
#print axioms FiniteSums.grid.nat
#print axioms FiniteSums.grid.vec
#print axioms FiniteSums.piles.change
#print axioms FiniteSums.manySums.mk
#print axioms FiniteSums.manySums_nat
#print axioms FiniteSums.every_grid
