import Water.CircleTest

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Calibrate
open Paired Paired.Sard

open Last Thread Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! Rational bounds only. Divide the argument by 64, use ten
Taylor terms with the proved remainder, then take the 64th power. -/

def approx (t : ℝ) := ∑ k ∈ Finset.range 10, t^k / k.factorial
def err (t : ℝ) := t^10 * (11/36288000)

theorem exp_from_small {p m M l h : ℝ}
    (hp : x/64 = p) (he : p ∈ Icc (0:ℝ) 1)
    (hl : m ≤ approx p - err p) (hh : approx p + err p ≤ M)
    (hm : 0 ≤ m) (ha : l ≤ m^64) (hb : M^64 ≤ h) : exp x ∈ Icc l h := by
  have hv : |exp p-approx p| ≤ err p := by
    have h₁ := exp_bound (show |p| ≤ 1 by rw [abs_of_nonneg he.1];exact he.2)
      (by decide : 0 < 10)
    rw [abs_of_nonneg he.1] at h₁
    unfold approx err
    norm_num [Nat.factorial] at h₁ ⊢
    exact h₁
  have he' : exp x = exp p ^ 64 := by
    rw [← exp_nat_mul];push_cast;congr 1;linarith
  rw [he']
  obtain ⟨hu,hv'⟩ := abs_le.mp hv
  exact ⟨ha.trans (pow_le_pow_left₀ hm (show m ≤ exp p by linarith) _),
    (pow_le_pow_left₀ (exp_pos _).le (show exp p ≤ M by linarith) _).trans hb⟩

theorem bracket_base_lower :
    odds 0.32937313 ∈ Icc (4.6876350765:ℝ) 4.6876350766 := by
  unfold odds
  apply exp_from_small (m := 1.0244332196736) (M := 1.0244332196737) rfl
  all_goals norm_num [approx,err,Finset.sum_range_succ,Nat.factorial]

theorem bracket_base_upper :
    odds 0.32937314 ∈ Icc (4.6876345401:ℝ) 4.6876345403 := by
  unfold odds
  apply exp_from_small (m := 1.0244332178422) (M := 1.0244332178423) rfl
  all_goals norm_num [approx,err,Finset.sum_range_succ,Nat.factorial]

theorem bracket_test :
    odds 0.11574561 ∈ Icc (1823.9144138:ℝ) 1823.9144139 := by
  unfold odds
  apply exp_from_small (m := 1.1244837780200) (M := 1.1244837780201) rfl
  all_goals norm_num [approx,err,Finset.sum_range_succ,Nat.factorial]


theorem bracket_lower :
    Echo.radius 99.32937313 ∈ Icc (0.02197750001:ℝ) 0.02197750003 := by
  rw [Echo.radius,gain,show (99.32937313:ℝ)-99 = 0.32937313 by norm_num,
    adjust (by norm_num)]
  have he := odds_pos 0.32937313
  constructor
  · rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    linarith [bracket_base_lower.2]
  rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
  linarith [bracket_base_lower.1]

theorem bracket_upper :
    Echo.radius 99.32937314 ∈ Icc (0.02197750209:ℝ) 0.0219775021 := by
  rw [Echo.radius,gain,show (99.32937314:ℝ)-99 = 0.32937314 by norm_num,
    adjust (by norm_num)]
  have he := odds_pos 0.32937314
  constructor
  · rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    linarith [bracket_base_upper.2]
  rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
  linarith [bracket_base_upper.1]

theorem test_widths :
    spanSq 99.32937313 ∈ Ioc (0:ℝ) 0.123650690 ∧
    spanSq 99.32937314 ∈ Icc (0.123650713:ℝ) (1/8) := by
  unfold spanSq
  have ha := bracket_lower.1
  have hb := bracket_upper.1
  have hc := bracket_lower.2
  have hd := bracket_upper.2
  refine ⟨⟨by nlinarith,by nlinarith⟩,by nlinarith,by nlinarith⟩

theorem test_values :
    wall 0.11574561 ∈ Icc (24.03662321:ℝ) 24.0366233 ∧
    grad 0.11574561 ∈ Icc (-1416.4912554:ℝ) (-1416.4912552) := by
  have hl := bracket_test.1
  have hh := bracket_test.2
  norm_num [wall,grad,speed,Echo.pair,Set.mem_Icc] at hl hh ⊢
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

end Water.Calibrate
