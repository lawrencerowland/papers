import Water.Arrange

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

/-! The height excess close to the board is proportional to η².
After rescaling, all cutters will have a common curvature bound. -/

def ramp (s : ℝ) := 4 - (4-s)*smoothTransition ((4-s)/3)

@[fun_prop] theorem ramp_smooth : ContDiff ℝ ∞ ramp := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold ramp;fun_prop

theorem ramp_low {s : ℝ} (hs : s ≤ 1) : ramp s = s := by
  rw [ramp,smoothTransition.one_of_one_le (by linarith : 1 ≤ (4-s)/3)]
  ring

theorem ramp_high {s : ℝ} (hs : 4 ≤ s) : ramp s = 4 := by
  rw [ramp,smoothTransition.zero_of_nonpos (by linarith : (4-s)/3 ≤ 0)]
  ring

theorem ramp_le (s : ℝ) : ramp s ≤ 4 := by
  rcases le_total 4 s with h | h
  · exact (ramp_high h).le
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr h) (smoothTransition.nonneg _))

theorem ramp_mono : Monotone ramp := by
  intro s t h
  rcases le_total 4 t with ht|ht
  · rw [ramp_high ht];exact ramp_le _
  apply sub_le_sub_left
  apply mul_le_mul (sub_le_sub_left h _)
    (smoothTransition.monotone (by linarith : (4-t)/3 ≤ (4-s)/3))
    (smoothTransition.nonneg _) (by linarith)

def curtain (d t : ℝ) := smoothTransition ((d-t)/(d-1/20))

@[fun_prop] theorem curtain_smooth (d : ℝ) : ContDiff ℝ ∞ (curtain d) := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold curtain
  by_cases hd : d - 1/20 = 0
  · simp only [hd,div_zero];fun_prop
  fun_prop (disch := assumption)

theorem curtain_inside {d t : ℝ} (hd : 1/20 < d) (ht : t ≤ 1/20) :
    curtain d t = 1 := smoothTransition.one_of_one_le
  ((one_le_div (sub_pos.mpr hd)).mpr (by linarith))

theorem curtain_outside {d t : ℝ} (hd : 1/20 < d) (ht : d ≤ t) :
    curtain d t = 0 := smoothTransition.zero_of_nonpos
  (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

namespace Board
variable (B : Board) {t : ℝ}

def shelfBase (t : ℝ) := 200 + B.η^2*t^2 + B.η^2*(1-B.η^2)*ramp ((t/B.η)^2)

theorem coeff : 0 ≤ B.η^2*(1-B.η^2) :=
  mul_nonneg (sq_nonneg _) (by nlinarith [B.pos,B.cap])

theorem shelf_even (t : ℝ) : B.shelfBase (-t) = B.shelfBase t := by
  simp [shelfBase,neg_div]

theorem shelf_low (h : |t| ≤ B.η) : B.shelfBase t = 200 + t^2 := by
  have hu : (t/B.η)^2 ≤ 1 := by
    have hl : |t/B.η| ≤ 1 := by rw [abs_div,abs_of_pos B.pos];exact (div_le_one B.pos).mpr h
    nlinarith [sq_abs (t/B.η),abs_nonneg (t/B.η)]
  rw [shelfBase,ramp_low hu]
  have := B.pos
  field_simp
  ring

theorem shelf_full (h : 2*B.η ≤ |t|) :
    B.shelfBase t = 200 + B.η^2*(4-4*B.η^2+t^2) := by
  have hu : 4 ≤ (t/B.η)^2 := by
    have hl : 2 ≤ |t/B.η| := by rw [abs_div,abs_of_pos B.pos];exact (le_div_iff₀ B.pos).mpr h
    nlinarith [sq_abs (t/B.η)]
  rw [shelfBase,ramp_high hu];ring

theorem shelf_lower (t : ℝ) : 200 ≤ B.shelfBase t := by
  have ht := (ramp_low (show (0:ℝ) ≤ 1 by norm_num)).symm.trans_le
    (ramp_mono (sq_nonneg (t/B.η)))
  exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ B.η^2*t^2))
    (le_add_of_nonneg_right (mul_nonneg B.coeff ht))

theorem shelf_upper (h : |t| ≤ 2) : B.shelfBase t ≤ 210 := by
  have he := mul_le_mul_of_nonneg_left (ramp_le ((t/B.η)^2)) B.coeff
  have hh := mul_le_mul_of_nonneg_left
    (show t^2 ≤ 4 by nlinarith [sq_abs t,abs_nonneg t]) (sq_nonneg B.η)
  unfold shelfBase
  nlinarith [B.pos,B.cap,sq_nonneg (B.η^2)]

@[fun_prop] theorem shelf_smooth : ContDiff ℝ ∞ B.shelfBase := by
  have h := B.pos
  unfold shelfBase;fun_prop (disch := positivity)

theorem shelf_speed (h : 0 < t) :
    ∃ c, 0 < c ∧ HasDerivAt B.shelfBase c t := by
  have hp := B.pos
  have ha := (hasDerivAt_id' t).pow 2
  have hm := (ramp_smooth.differentiable (by simp) ((t/B.η)^2)).hasDerivAt
  have hh := ((((hasDerivAt_id' t).div_const B.η).pow 2))
  refine ⟨_,?_,((ha.const_mul (B.η^2)).const_add 200).add ((hm.comp t hh).const_mul _)⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg B.coeff (mul_nonneg ramp_mono.deriv_nonneg (by positivity)))

end Board
end Water.Trade
