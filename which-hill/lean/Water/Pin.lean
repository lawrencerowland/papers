import Water.Scale

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Fare
open Paired Paired.Sard

open Last RootRidge FixedFloor
open scoped NNReal

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open SixCases

/-! A point measurement in a *known* model. The location is chosen
before either landscape is specified. On this row the sine is 1/2.
Place the marker on a flank of the bump for every allowable gain. -/

def pinY := atTurn (π-π/6) 1
def cutback := 1 - S (128*pinY-1)
def pin : Plane := flatten.map.symm (-3/128,pinY)
def signal (g : ℝ) := 1-(3/8+g/2)^2

theorem pin_row : pinY ∈ Ioo (0:ℝ) (1/64) := by
  have hp : 1/2 ≤ π/6 := sin_pi_div_six ▸ (Real.sin_le (show 0 ≤ π/6 by positivity))
  have ha : 17/2 ≤ π-π/6+(1:ℕ)*(2*π) := by push_cast;linarith
  have h₀ : 0 < π-π/6+(1:ℕ)*(2*π) := by linarith
  refine ⟨by unfold pinY atTurn;positivity,?_⟩
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (by norm_num : (0:ℝ)<17/2) ha) 2) (by norm_num)

theorem cutback_range : cutback ∈ Ioc (0:ℝ) 1 :=
  ⟨sub_pos.mpr (smoothTransition.lt_one_of_lt_one (by linarith [pin_row.2])),
    sub_le_self _ (smoothTransition.nonneg _)⟩

theorem sensed (u : ℝ) : cutback*gain u ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg cutback_range.1.le (gain_bound u).1,
    mul_le_one₀ cutback_range.2 (gain_bound u).1 (gain_bound u).2⟩

theorem pin_in : pin ∈ frame := by
  apply flatten.flip.into
  obtain ⟨hy,h⟩ := pin_row
  rw [← square_eq]
  exact ⟨by norm_num [strip],by constructor <;> linarith⟩

theorem pin_eq (hu : u ∈ Icc (98:ℝ) 99) :
    landscape u pin = foot pinY + extra pinY * S (signal (cutback*gain u)) := by
  rw [left hu.2]
  change bank u (flatten.map (flatten.map.symm (-3/128,pinY))) = _
  have hr : sin (RootRidge.phase pinY) = 1/2 := by
    rw [pinY,reads (by linarith [pi_pos]) pin_row.1,sin_add_nat_mul_two_pi,
      sin_pi_sub,sin_pi_div_six]
  have hc : centre u pinY = cutback*gain u/32 := by
    rw [centre,wave,bonus_off hu.1,hr,
      smoothTransition.zero_of_nonpos (by linarith [pin_row.2] : 2*pinY-1 ≤ 0)]
    unfold cutback
    ring
  rw [flatten.map.apply_symm_apply,bank,right_side _ _ pin_row.1.le,
    taper_full (by norm_num : |(-3:ℝ)/128| ≤ 8/5),one_mul,RootRidge.row,hc]
  unfold bump signal
  congr 3
  ring

theorem gain_strict : StrictAntiOn gain (Icc (98:ℝ) 99) := by
  intro x hx y hy h
  exact step_strict ⟨by linarith [hy.2],by linarith [hy.1]⟩
    ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by linarith)

theorem pin_response :
    ∃ c > (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
      c * (y-x) ≤ S (signal x) - S (signal y) := by
  have hi (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
      signal z ∈ Icc (15/64:ℝ) (15/16) := by
    unfold signal
    constructor <;> nlinarith [hz.1,hz.2]
  have hs : ContDiff ℝ ∞ S := smoothTransition.contDiff
  obtain ⟨a,ha,hm⟩ := (isCompact_Icc (a := (15/64:ℝ)) (b := 15/16)).exists_isMinOn
    (nonempty_Icc.mpr (by norm_num)) (hs.continuous_deriv (by simp)).continuousOn
  have hp : 0 < deriv S a := step_speed ⟨by linarith [ha.1],by linarith [ha.2]⟩
  refine ⟨deriv S a / 4,by positivity,fun x hx y hy h => ?_⟩
  rcases h.eq_or_lt with rfl|hlt
  · simp
  have he : (y-x)/4 ≤ signal x-signal y := by
    unfold signal
    nlinarith [pow_le_pow_left₀ hx.1 hlt.le 2]
  have hh : signal y < signal x := by linarith
  obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope S hh hs.continuous.continuousOn
    (hs.differentiable (by simp)).differentiableOn
  have hv : deriv S a ≤ deriv S z := hm
    (show z ∈ Icc (15/64:ℝ) (15/16) from ⟨(hi _ hy).1.trans hz.1.le,hz.2.le.trans (hi _ hx).2⟩)
  rw [hz',le_div_iff₀ (sub_pos.mpr hh)] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left he hp.le]

theorem measured :
    ∃ c > (0:ℝ), ∀ u ∈ Icc (98:ℝ) 99, ∀ v ∈ Icc (98:ℝ) 99, u ≤ v →
      c * (gain u-gain v) ≤ landscape v pin - landscape u pin := by
  obtain ⟨c,hc,h⟩ := pin_response
  have he := extra_pos (y := pinY) ⟨pin_row.1,by linarith [pin_row.2]⟩
  refine ⟨extra pinY*c*cutback,mul_pos (mul_pos he hc) cutback_range.1,fun u hu v hv ho => ?_⟩
  rw [pin_eq hu,pin_eq hv]
  linarith only [mul_le_mul_of_nonneg_left
    (h _ (sensed v) _ (sensed u) (mul_le_mul_of_nonneg_left (gain_strict.antitoneOn hu hv ho)
      cutback_range.1.le)) he.le]

theorem single_pin : StrictMonoOn (fun u => landscape u pin) (Icc (98:ℝ) 99) := by
  obtain ⟨c,hc,h⟩ := measured
  intro x hx y hy hxy
  exact sub_pos.mp ((mul_pos hc (sub_pos.mpr (gain_strict hx hy hxy))).trans_le
    (h _ hx _ hy hxy.le))

end Water.Fare
