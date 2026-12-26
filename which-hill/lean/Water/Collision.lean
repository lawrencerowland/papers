import Water.Crux

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.RootRidge
open Paired Paired.Sard

open Last
open Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

open Thread (tiny_in finiteAt)
open Together (both)

/-! Each full turn forces a lateral variation of at least
1/(1024(n+1)) km for an exact-budget crossing. -/

theorem one_turn {n : ℕ} {X V : ℝ → ℝ}
    (hs : ∀ y ∈ times, 400 ≤ bank 98 (X y,y))
    (hd : ∀ y ∈ times, ∀ z ∈ times, y ≤ z → |X z-X y| ≤ V z-V y)
    (hk : MonotoneOn (fun y => bank 98 (X y,y)) (Icc 0 1))
    (hr : eastRow n ∈ shallow) (hm : midRow n ∈ shallow) (hl : westRow n ∈ shallow) :
    due n ≤ V (eastRow n)-V (westRow n) := by
  by_contra! h
  have he := east_charge le_rfl hr (hs _ (tiny_in hr))
  rw [bonus_off le_rfl,zero_mul,zero_div] at he
  have hw := west_charge le_rfl hl (hs _ (tiny_in hl))
  have ho := (rows_order n).2
  have h₁ := hd _ (tiny_in hl) _ (tiny_in hm) ho.1
  have h₂ := hd _ (tiny_in hm) _ (tiny_in hr) ho.2
  have h₃ := hd _ (tiny_in hl) _ (tiny_in hr) (ho.1.trans ho.2)
  have hh : |X (eastRow n)| ≤ due n := by
    rw [abs_of_pos he]
    linarith [le_abs_self (X (eastRow n)-X (westRow n))]
  have hm' : |X (midRow n)| ≤ 3/1024 := by
    rw [abs_le]
    constructor <;> linarith [due_le n,abs_nonneg (X (eastRow n)-X (midRow n)),
      abs_nonneg (X (midRow n)-X (westRow n)),le_abs_self (X (eastRow n)-X (midRow n)),
      le_abs_self (X (midRow n)-X (westRow n))]
  have hb : bank 98 (X (midRow n),midRow n) ≤ bank 98 (X (eastRow n),eastRow n) :=
    hk ⟨hm.1.le,(tiny_in hm).2⟩ ⟨hr.1.le,(tiny_in hr).2⟩ ho.2
  linarith [mid_high hm hm',east_low hr hh,exp_pos (-(4*midRow n)⁻¹)]

theorem incompatible : ¬ both (terrain 98) := by
  intro h
  obtain ⟨X,V,hs,hd,hk⟩ := counted (Together.move across (Together.move wrap h))
  have hv : MonotoneOn V times := fun _ ha _ hb h =>
    sub_nonneg.mp ((abs_nonneg _).trans (hd _ ha _ hb h))
  exact unbounded hv (by norm_num : (0:ℝ) < 1/1024)
    (fun _ => one_turn hs hd hk)

theorem separate_walks : Admissible (terrain 98) ∧ bestPass (terrain 98) = 400 ∧
    finiteAt (terrain 98) 400 ∧ feasible (terrain 98) 400 ∧ ¬ both (terrain 98) :=
  ⟨actual 98,(fixed_pass 98).2,finite_walk,balanced 98,incompatible⟩

end Water.RootRidge
