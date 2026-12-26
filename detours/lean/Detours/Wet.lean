import Detours.Gates
import Mathlib.Analysis.PSeries

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real
namespace Wet

variable {s z b B r₀ : ℝ} {μ : Measure ℝ} {f : Plane → ℝ}

/-- Half-open so the pass level itself pays nothing. -/
def wet (s r : ℝ) := Ico (s-r) s
def width (n : ℕ) := ((1/2:ℝ)^n)^2
def charge (s : ℝ) (n : ℕ) (z : ℝ) :=
  (wet s (width n)).indicator (fun _ => (2:ℝ≥0∞)^(n+1)) z

def bill (μ : Measure ℝ) (s : ℝ) (n : ℕ) :=
  (2:ℝ)^(n+1)*μ.real (wet s (width n))

theorem point (s z : ℝ) :
    weight 0 s z ≤ 1 + ∑' n, charge s n z := by
  by_cases h : z < s
  · have hd := sub_pos.mpr h
    rw [weight,if_pos h,max_eq_right hd.le]
    rcases le_or_gt (s-z) 1 with hh|hh
    · obtain ⟨n,hl,hr⟩ := exists_nat_pow_near_of_lt_one (Real.sqrt_pos.mpr hd)
        (by simpa using Real.sqrt_le_sqrt hh)
        (by norm_num : 0 < (1/2:ℝ)) (by norm_num)
      have hi : z ∈ wet s (width n) :=
        ⟨by unfold width;linarith [(Real.sqrt_le_iff.mp hr).2],h⟩
      apply le_trans _ (le_add_left (ENNReal.le_tsum (f := fun i => charge s i z) n))
      rw [charge,indicator_of_mem hi]
      have he := (one_div_le_one_div_of_le (by positivity) hl.le)
      rw [one_div (√(s-z)),one_div,one_div,inv_pow,inv_inv] at he
      rw [one_div,← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal he
    have hi : 1 ≤ √(s-z) := Real.le_sqrt_of_sq_le (by linarith)
    apply le_trans _ (le_add_right le_rfl)
    simpa using ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le zero_lt_one hi)
  rw [weight,if_neg h];exact bot_le

theorem dini [IsFiniteMeasure μ] (h : Summable (bill μ s)) : moment s μ ≠ ⊤ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (lintegral_mono (μ := μ) (point s))
  have hm (n : ℕ) : Measurable (charge s n) :=
    measurable_const.indicator (show MeasurableSet (wet s (width n)) from measurableSet_Ico)
  rw [lintegral_add_left measurable_const,lintegral_const,
    lintegral_tsum (fun n => (hm n).aemeasurable)]
  have he (n : ℕ) : (∫⁻ z, charge s n z ∂μ) = ENNReal.ofReal (bill μ s n) := by
    unfold charge bill
    rw [lintegral_indicator (show MeasurableSet (wet s (width n)) from measurableSet_Ico),
      setLIntegral_const,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold bill;positivity) h,one_mul]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,ENNReal.ofReal_lt_top⟩

theorem sufficient (hf : Admissible f) (h : Summable (bill (law f) (bestPass f))) :
    ∃ d, crosses f (bestPass f) d ∧ bestPass f ∈ floors f :=
  forced hf (dini (μ := Measure.map f ground) h)


theorem series (hb : 1 < b) (hB : 0 ≤ B) (hr : 0 < r₀)
    (h : ∀ r ∈ Ioo 0 r₀, μ.real (wet s r) ≤ B*√r / (1+log (1/r))^b) :
    Summable (bill μ s) := by
  have hl : 0 < log 4 := Real.log_pos (by norm_num)
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_rpow.mpr hb).mul_left (2*B / (log 4)^b))
  rw [Nat.cofinite_eq_atTop]
  have ht : Tendsto width atTop (𝓝 0) := by
    unfold width
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num)).pow 2
  filter_upwards [ht.eventually (eventually_lt_nhds hr),eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < width n := by unfold width;positivity
  have hw : √(width n) = (1/2:ℝ)^n := Real.sqrt_sq (by positivity)
  have hh : log (1/width n) = (n:ℝ)*log 4 := by
    rw [width,one_div,← inv_pow,← inv_pow,← pow_mul,mul_comm n 2,pow_mul]
    norm_num [Real.log_pow]
  have hi := h _ ⟨hp,hn⟩
  rw [hw,hh] at hi
  have hu : 0 < (n:ℝ) := by exact_mod_cast hn'
  rw [bill,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left hi (show 0 ≤ (2:ℝ)^(n+1) by positivity)).trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ B*(1/2:ℝ)^n)
      (by positivity : 0 < ((n:ℝ)*log 4)^b)
      (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one)
        (by linarith : 0 ≤ b))) (show 0 ≤ (2:ℝ)^(n+1) by positivity))
  rw [Real.mul_rpow hu.le hl.le,pow_succ,one_div,inv_pow]
  exact le_of_eq (by field_simp)

theorem logarithm (hf : Admissible f) (hb : 1 < b) (hB : 0 ≤ B) (hr : 0 < r₀)
    (h : ∀ r ∈ Ioo 0 r₀, (law f).real (wet (bestPass f) r) ≤
      B*√r / (1+log (1/r))^b) :
    ∃ d, crosses f (bestPass f) d ∧ bestPass f ∈ floors f :=
  sufficient hf (series hb hB hr h)

end Wet
end Detours
