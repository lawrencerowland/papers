import Water.Moments

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Scan
open Paired Paired.Sard Paired.Layout

/-! A localized polynomial weight. This is a fourth power of a
normalized trigonometric kernel at dyadic degree. The estimates use
only its polynomial double-angle relation. -/

open Polynomial

def wave (a : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1 - C (1/16) * (X-C a)^2
  | k+1 => C 2 * (wave a k)^2 - 1

def pulse (a : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | k+1 => pulse a k * wave a k

def width (k : ℕ) := (4:ℝ)/2^k
def kern (a : ℝ) (k : ℕ) (x : ℝ) := ((pulse a k).eval x)^4

variable {a x : ℝ}

theorem degrees (a : ℝ) (k : ℕ) :
    (wave a k).natDegree ≤ 2*2^k ∧ (pulse a k).natDegree ≤ 2*(2^k-1) := by
  induction k with
  | zero =>
    rw [wave,pulse]
    constructor
    · apply (natDegree_sub_le _ _).trans
      apply max_le
      · simp
      apply (natDegree_C_mul_le _ _).trans
      apply natDegree_pow_le.trans
      simp
    simp
  | succ k ih =>
    rw [wave,pulse,pow_succ (2:ℕ) k]
    have hp : 0 < 2^k := by positivity
    constructor
    · apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply (natDegree_C_mul_le _ _).trans
        apply natDegree_pow_le.trans
        omega
      simp
    apply natDegree_mul_le.trans
    omega

theorem kern_degree (a : ℝ) (k : ℕ) :
    ((pulse a k)^4).natDegree ≤ 8*(2^k-1) := by
  apply natDegree_pow_le.trans
  have h := (degrees a k).2
  omega

theorem eval_cont (p : Polynomial ℝ) : Continuous (fun x : ℝ => p.eval x) := by
  simp only [Polynomial.eval_eq_sum_range]
  fun_prop

theorem kern_cont (a : ℝ) (k : ℕ) : Continuous (kern a k) :=
  (eval_cont _).pow _

theorem kern_pos (a : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ kern a k x := by
  unfold kern;positivity

theorem width_bounds (k : ℕ) : 0 < width k ∧ width k ≤ 4 := by
  unfold width
  have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem width_sq (k : ℕ) : (width k)^2 * 4^k = 16 := by
  rw [width,div_pow,← pow_mul,mul_comm k, pow_mul]
  norm_num

theorem span_bound (ha : a ∈ strip) (hx : x ∈ strip) : (x-a)^2 ≤ 16 := by
  nlinarith [show -4 ≤ x-a by linarith [hx.1,ha.2],
    show x-a ≤ 4 by linarith [hx.2,ha.1]]

theorem wave_zero (a x : ℝ) : (wave a 0).eval x = 1-(x-a)^2/16 := by
  simp [wave]
  ring

theorem wave_next (a x : ℝ) (k : ℕ) :
    (wave a (k+1)).eval x = 2*((wave a k).eval x)^2 - 1 := by
  simp [wave]

theorem pulse_next (a x : ℝ) (k : ℕ) :
    (pulse a (k+1)).eval x = (pulse a k).eval x * (wave a k).eval x := by
  simp [pulse]

theorem trig_bounds (ha : a ∈ strip) (hx : x ∈ strip) (k : ℕ) :
    |(wave a k).eval x| ≤ 1 ∧ |(pulse a k).eval x| ≤ 1 ∧
    1-(wave a k).eval x ≤ 4^k*((x-a)^2/16) ∧
    1-(pulse a k).eval x ≤ 4^k*((x-a)^2/16) := by
  induction k with
  | zero =>
    rw [wave_zero,pulse,eval_one,pow_zero,one_mul]
    simp only [abs_le]
    have h := span_bound ha hx
    constructor
    · constructor <;> nlinarith [sq_nonneg (x-a)]
    exact ⟨by norm_num,by linarith,by nlinarith [sq_nonneg (x-a)]⟩
  | succ k ih =>
    rw [wave_next,pulse_next,pow_succ (4:ℝ) k]
    obtain ⟨hb,hc,hd,he⟩ := ih
    have hw := abs_le.mp hb
    have hp := abs_le.mp hc
    refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,?_,?_⟩
    · nlinarith [sq_nonneg ((wave a k).eval x)]
    · nlinarith [hw.1,hw.2]
    · rw [abs_mul]
      exact mul_le_one₀ hc (abs_nonneg _) hb
    · nlinarith [sq_nonneg (1-(wave a k).eval x)]
    have hq := mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hw.2)
    linarith [show 0 ≤ 4^k*((x-a)^2/16) by positivity]

theorem double_angle (a x : ℝ) (k : ℕ) :
    4^k * ((pulse a k).eval x)^2 * (1-((wave a 0).eval x)^2) =
      1-((wave a k).eval x)^2 := by
  induction k with
  | zero => simp [pulse]
  | succ k ih =>
    rw [pow_succ,pulse_next,wave_next]
    linear_combination 4*((wave a k).eval x)^2 * ih

theorem kernel_peak (ha : a ∈ strip) (hx : x ∈ strip) (k : ℕ)
    (hd : |x-a| ≤ width k/2) : 1/4 ≤ kern a k x := by
  have hh := (trig_bounds ha hx k).2.2.2
  have hh' : (x-a)^2 ≤ (width k)^2/4 := by
    nlinarith [abs_nonneg (x-a),sq_abs (x-a)]
  have hp : 3/4 ≤ (pulse a k).eval x := by
    linarith [mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ (4:ℝ)^k),width_sq k]
  exact le_trans (by norm_num : (1/4:ℝ) ≤ (3/4)^4)
    (pow_le_pow_left₀ (by norm_num) hp 4)

theorem kernel_decay (ha : a ∈ strip) (hx : x ∈ strip) (k : ℕ) :
    (x-a)^2 * kern a k x ≤ 4*(width k)^4/((width k)^2+(x-a)^2) := by
  have h := trig_bounds ha hx k
  have h0 := span_bound ha hx
  have he := double_angle a x k
  rw [wave_zero] at he
  have hlow : (x-a)^2/16 ≤ 1-(1-(x-a)^2/16)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg (x-a))]
  have hp := mul_le_mul_of_nonneg_left hlow
    (by positivity : 0 ≤ 4^k*((pulse a k).eval x)^2)
  have h1 : (x-a)^2*((pulse a k).eval x)^2 ≤ (width k)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (4:ℝ)^k)
    linarith [width_sq k,sq_nonneg ((wave a k).eval x)]
  have h2 : ((pulse a k).eval x)^2 ≤ 1 := by
    have hh := abs_le.mp h.2.1
    nlinarith [hh.1,hh.2]
  have h3 : ((width k)^2+(x-a)^2)*((pulse a k).eval x)^2 ≤ 2*(width k)^2 := by
    linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (width k))]
  have hh := (width_bounds k).1
  apply (le_div_iff₀ (by positivity)).mpr
  unfold kern
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  linarith [mul_nonneg (sq_nonneg (width k))
    (show 0 ≤ ((width k)^2+(x-a)^2)*((pulse a k).eval x)^4 by positivity)]

end Water.Scan
