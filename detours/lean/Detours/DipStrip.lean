import Detours.DipSequence

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Water.Thread (step_small step_half surplus step_twice step_gap)

def edgeY : ℝ := 1/8192
def margin : ℝ := 79/65536
def slackY : ℝ := 400*S (edgeY/2)
def shaft (y x : ℝ) := y ∈ Icc (0:ℝ) (1/128) ∧ |x| ≤ 3/16

variable {x y z r a δ : ℝ} {N M : Plan}

theorem positive_slack : 0 < slackY :=
  mul_pos (by norm_num) (smoothTransition.pos_of_pos (by norm_num [edgeY]))

theorem chart_value (N : Plan) (h : shaft y x) :
    hills N (y,x) = foot y + extra y * bump (x-centre (sway (frequency N)) y) := by
  rw [hills,unrolled _ h.2 h.1,base,right_side _ _ h.1.1,
    taper_full (show |x| ≤ 8/5 by linarith [h.2]),one_mul]
  rfl

theorem axis_wide {w : ℝ → ℝ} (hy : y ∈ Ioc (0:ℝ) (1/64))
    (hx : |x| ≤ 3/16) (hc : 2*y ≤ 1-256*(x-centre w y)^2) :
    400 ≤ base w (x,y) := by
  have hw : S (2*y) ≤ bump (x-centre w y) := smoothTransition.monotone hc
  have hb := mul_le_mul (surplus hy).1 hw (smoothTransition.nonneg _)
    ((mul_nonneg (by norm_num) (smoothTransition.nonneg _)).trans (surplus hy).1)
  rw [base,right_side _ _ hy.1.le,taper_full (by linarith : |x| ≤ 8/5),one_mul,
    ground_right hy.1.le]
  unfold centre at hb
  linarith [step_twice hy]

theorem spine (N : Plan) (hy : y ∈ Icc (0:ℝ) (1/128)) :
    400 ≤ hills N (y,0) := by
  rw [hills,unrolled _ (by norm_num) hy]
  rcases hy.1.eq_or_lt with h|h
  · subst y
    rw [base,right_side _ _ le_rfl,taper_full (by norm_num : |(0:ℝ)| ≤ 8/5),
      one_mul,base_mid]
    exact le_add_of_nonneg_right (mul_nonneg (extra_nonneg (by norm_num [strip]))
      (bump_bound _).1)
  exact ample _ ⟨h,by linarith [hy.2]⟩

theorem tunnel (N : Plan) (hy : y ∈ Icc (0:ℝ) edgeY) (hx : |x| ≤ margin) :
    400 ≤ hills N (y,x) := by
  have hy' : y ∈ Icc (0:ℝ) (1/128) :=
    ⟨hy.1,hy.2.trans (by norm_num [edgeY])⟩
  have hx' := hx.trans (show margin ≤ 3/16 by norm_num [margin])
  rw [hills,unrolled _ hx' hy']
  rcases hy.1.eq_or_lt with h|h
  · subst y
    rw [base,right_side _ _ le_rfl,taper_full (by linarith : |x| ≤ 8/5),one_mul,base_mid]
    exact le_add_of_nonneg_right (mul_nonneg (extra_nonneg (by norm_num [strip]))
      (bump_bound _).1)
  apply axis_wide ⟨h,by linarith [hy'.2]⟩ hx'
  have hu := (abs_sub _ _).trans
    (add_le_add hx (limit_swing (frequency N) (show y ≤ 1/64 by linarith [hy'.2])))
  have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hh
  have hr := hy.2
  unfold edgeY at hr
  unfold margin amplitude at hh
  linarith

theorem shrink_point (h : shaft y x) (he : a ≤ hills N (y,x)) (ha : a ≤ 400)
    (hz : z ∈ uIcc 0 x) : (y,z) ∈ dry (hills N) a := by
  have hx := abs_le.mp h.2
  have hb : |z| ≤ 3/16 := by
    rw [abs_le]
    rcases mem_uIcc.mp hz with h|h <;> constructor <;> linarith [h.1,h.2,hx.1,hx.2]
  have hm : y ∈ strip := ⟨by linarith [h.1.1],by linarith [h.1.2]⟩
  refine ⟨in_square hm (show z ∈ strip from
    ⟨by linarith [(abs_le.mp hb).1],by linarith [(abs_le.mp hb).2]⟩),?_⟩
  have h0 := ha.trans (spine N h.1)
  rw [chart_value N ⟨h.1,hb⟩]
  rw [chart_value N h] at he
  rw [chart_value N ⟨h.1,by norm_num⟩] at h0
  let c := centre (sway (frequency N)) y
  have right (u : ℝ) (hu : |z-c| ≤ |u-c|) :
      foot y + extra y * bump (u-c) ≤ foot y + extra y * bump (z-c) := by
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (extra_nonneg hm)
    apply smoothTransition.monotone
    have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,sq_abs] at hs
    linarith
  rcases le_total z c with hu|hu
  · rw [mem_uIcc] at hz
    rcases hz with h|h
    · exact h0.trans (right 0 (by linarith [h.1,abs_of_nonpos (sub_nonpos.mpr hu),neg_le_abs (0-c)]))
    exact he.trans (right x (by linarith [h.1,abs_of_nonpos (sub_nonpos.mpr hu),neg_le_abs (x-c)]))
  rw [mem_uIcc] at hz
  rcases hz with h|h
  · exact he.trans (right x (by linarith [h.2,abs_of_nonneg (sub_nonneg.mpr hu),le_abs_self (x-c)]))
  exact h0.trans (right 0 (by linarith [h.2,abs_of_nonneg (sub_nonneg.mpr hu),le_abs_self (0-c)]))

end Descent
end Detours
