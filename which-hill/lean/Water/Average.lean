import Water.Transects

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Water.Detour
open Paired Paired.Sard

variable {K J : Set Plane} {p q r : Plane} {s t d e a b c : ℝ} {f : Plane → ℝ}

open Real intervalIntegral
variable {u C δ : ℝ}

/-- Ground at or above the target level is never charged, even for an atom. -/
def weight (δ s h : ℝ) : ℝ≥0∞ :=
  if h < s then ENNReal.ofReal (1 / √(max δ (s-h))) else 0

theorem weight_m (δ s : ℝ) : Measurable (weight δ s) := by
  unfold weight
  exact Measurable.ite measurableSet_Iio
    (measurable_const.div (measurable_const.max (measurable_const.sub measurable_id)).sqrt).ennreal_ofReal
    measurable_const

theorem dry_zero (C : ℝ) (h : t ≤ u) : price C t u = 0 := by
  rw [price,sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h),div_zero,ENNReal.ofReal_zero]

theorem move_start (C a s u : ℝ) :
    (∫⁻ t in Ioc a s, price C t u) = ∫⁻ t in Ioc (max a u) s, price C t u := by
  have he : (Ioi u).indicator (fun t => price C t u) = fun t => price C t u :=
    indicator_eq_self.mpr (fun t ht => lt_of_not_ge (fun h => ht (dry_zero C h)))
  conv_lhs => rw [← he]
  rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_comm,Ioc_inter_Ioi]

theorem primitive (hu : u ≤ a) (ha : a ≤ s) :
    (∫⁻ t in Ioc a s, price 1 t u) = ENNReal.ofReal (2*(√(s-u)-√(a-u))) := by
  have hr : (-1:ℝ) < -(1/2) := by norm_num
  have hh := (intervalIntegrable_rpow' (a := a-u) (b := s-u) hr).comp_sub_right u
  rw [sub_add_cancel,sub_add_cancel] at hh
  have hn : 0 ≤ᶠ[ae (volume.restrict (Ioc a s))]
      (fun t : ℝ => (t-u) ^ (-(1/2:ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg (sub_nonneg.mpr (hu.trans ht.1.le)) _
  have hi := ofReal_integral_eq_lintegral_ofReal hh.1 hn
  rw [← integral_of_le ha, integral_comp_sub_right (fun t => t ^ (-(1/2:ℝ))),
    integral_rpow (Or.inl hr),show (-(1/2:ℝ))+1=1/2 by norm_num,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hi
  rw [show 2*(√(s-u)-√(a-u)) = (√(s-u)-√(a-u))/(1/2) by ring,hi]
  refine setLIntegral_congr_fun measurableSet_Ioc ?_
  intro t ht
  change ENNReal.ofReal (1/√(t-u)) = ENNReal.ofReal ((t-u)^(-(1/2:ℝ)))
  rw [Real.rpow_neg (sub_nonneg.mpr (hu.trans ht.1.le)),Real.sqrt_eq_rpow,one_div]

theorem primitive_bound (hd : 0 < δ) (hs : u < s) :
    2*(√(s-u)-√(max (s-δ) u-u)) ≤ δ*2*(1/√(max δ (s-u))) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (sqrt_pos.mpr (hd.trans_le (le_max_left _ _)))]
  rcases le_total (s-u) δ with h|h
  · rw [max_eq_left h,max_eq_right (show s-δ ≤ u by linarith),sub_self,sqrt_zero,sub_zero,
      mul_assoc]
    have hh := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (sqrt_nonneg δ)
    rw [mul_self_sqrt hd.le] at hh
    linarith
  rw [max_eq_right h,max_eq_left (show u ≤ s-δ by linarith)]
  have hh := Real.sqrt_le_sqrt (show s-δ-u ≤ s-u by linarith)
  have h1 := mul_le_mul_of_nonneg_left hh (sqrt_nonneg (s-δ-u))
  rw [mul_self_sqrt (by linarith : 0 ≤ s-δ-u)] at h1
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr hs.le)]

theorem one_price (hd : 0 < δ) (s u : ℝ) :
    (∫⁻ t in Ioc (s-δ) s, price 1 t u) ≤ ENNReal.ofReal δ * 2 * weight δ s u := by
  rw [move_start]
  by_cases hs : u < s
  · rw [primitive (le_max_right _ _) (max_le (by linarith) hs.le),weight,if_pos hs,
      ← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul hd.le,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (primitive_bound hd hs)
  rw [Ioc_eq_empty_of_le ((le_of_not_gt hs).trans (le_max_right _ _))]
  simp

theorem scale (hc : 0 ≤ C) (t u : ℝ) :
    price C t u = ENNReal.ofReal C * price 1 t u := by
  rw [price,price,← ENNReal.ofReal_mul hc,← mul_div_assoc,mul_one]

theorem average_price (hd : 0 < δ) (hc : 0 ≤ C) (s u : ℝ) :
    (∫⁻ t in Ioc (s-δ) s, price C t u) ≤
      ENNReal.ofReal δ * (2 * ENNReal.ofReal C) * weight δ s u := by
  simp_rw [scale hc]
  have hm : Measurable (fun t => price 1 t u) :=
    (measurable_const.div (measurable_id.sub measurable_const).sqrt).ennreal_ofReal
  rw [lintegral_const_mul _ hm]
  apply le_trans (mul_le_mul_of_nonneg_left (one_price hd s u) (show 0 ≤ ENNReal.ofReal C from bot_le))
  exact le_of_eq (by ring)

end Water.Detour
