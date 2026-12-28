import Grooves.Track
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Tilt
open Route
variable (A : Tilt) (B : Pulse) {n i : ℕ} {x y t a b d e : ℝ} {p q u v : Plane} {N : Ruler}

theorem level_mono : MonotoneOn A.level (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hx' : x ∈ reach := ⟨by linarith [hx.1],hx.2⟩
  have hy' : y ∈ reach := ⟨by linarith [hy.1],hy.2⟩
  have hc : centre x ^ 2 ≤ centre y ^ 2 :=
    pow_le_pow_left₀ (by simpa only [centre_zero] using centre_mono hx.1) (centre_mono hxy) _
  have h₂ : x^2 ≤ y^2 := pow_le_pow_left₀ hx.1 hxy _
  have h3 := sq_le hy'
  have wx := warp_bounds hx'
  have wy := warp_bounds hy'
  unfold level crown
  rw [mul_pow,mul_pow]
  rcases le_total (1/4) (x^2) with hs|hs
  · have hw : warp y ≤ warp x := by
      rw [warp,warp,min_eq_left (show 1-x^2 ≤ 3*x^2 by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wy.1 hw 2) (sq_nonneg A.β)
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 2-x^2-y^2 by linarith)]
  have hd : 0 ≤ y^2-x^2 := sub_nonneg.mpr h₂
  have hu : warp y - warp x ≤ 3*(y^2-x^2) := by
    rw [warp,warp,min_eq_right (show 3*x^2 ≤ 1-x^2 by linarith)]
    linarith [min_le_right (1-y^2) (3*y^2)]
  have hw : warp y ^ 2 - warp x ^ 2 ≤ 6*(y^2-x^2) := by
    nlinarith [mul_le_mul hu (show warp y + warp x ≤ 2 by linarith [wx.2,wy.2])
      (add_nonneg wy.1 wx.1) (by positivity)]
  have he := mul_le_mul_of_nonneg_left hw (sq_nonneg A.β)
  have hb := mul_le_mul_of_nonneg_right (show A.β^2 ≤ 1/64 by nlinarith [A.bp,A.small]) hd
  linarith [mul_nonneg hd (show 0 ≤ 2-x^2-y^2-3/4 by linarith)]

theorem level_anti (hx : x ∈ reach) (hxy : x ≤ y) (hy : y ≤ 0) : A.level y ≤ A.level x := by
  rw [← A.level_even y,← A.level_even x]
  exact A.level_mono ⟨by linarith,by linarith [hx.1]⟩ ⟨by linarith,by linarith [hx.1]⟩
    (by linarith)

def cost (x : ℝ) := if x ≤ 0 then 800-A.level x else 400
theorem cost_start : A.cost (-1) = 0 := by norm_num [cost,A.level_start]
theorem cost_stop : A.cost 1 = 400 := by norm_num [cost]
theorem charge (hx : x ∈ reach) (hy : y ∈ reach) (hxy : x ≤ y) :
    A.cost x ≤ A.cost y ∧ A.level x-A.level y ≤ A.cost y-A.cost x := by
  by_cases h : y ≤ 0
  · rw [cost,if_pos (hxy.trans h),cost,if_pos h]
    constructor <;> linarith [A.level_anti hx hxy h]
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨(not_le.mp h).le,hy.2⟩
  rw [cost,cost,if_neg h]
  split_ifs with hx'
  · have hv := A.level_anti hx hx' le_rfl
    have hu := A.level_mono (show (0:ℝ) ∈ Icc 0 1 by simp) hy' hy'.1
    constructor <;> linarith [A.level_mid]
  have hu := A.level_mono (show x ∈ Icc (0:ℝ) 1 from ⟨(not_le.mp hx').le,hx.2⟩) hy' hxy
  constructor <;> linarith

end Tilt

end Sharp
end Grooves
