import Water.Uniform

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff
namespace Water.Precision
open Paired Paired.Sard Paired.Layout
open Spiral Wrap
open Trade

/-! Regular polygons. A quarter-turn of the phase prevents the
noncentral vertices falling too close to either axis for odd m. -/

def angle (m j : ℕ) := (j:ℝ)*π/(2*m)
def skew (m j : ℕ) := π/4 + angle m j

theorem sin_many (t : ℝ) (n : ℕ) : |sin (n*t)| ≤ n*|sin t| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,add_mul,one_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem shifted_sine (t : ℝ) (n : ℕ) : |sin (t + n*π)| = |sin t| := by
  rw [sin_add_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

theorem cis_re (t : ℝ) : (cis t).re = cos t := Complex.exp_ofReal_mul_I_re t
theorem cis_im (t : ℝ) : (cis t).im = sin t := Complex.exp_ofReal_mul_I_im t

theorem cis_chord (x y : ℝ) :
    cis x - cis y = ((2*sin ((x-y)/2) : ℝ) : ℂ) * cis ((x+y)/2+π/2) := by
  apply Complex.ext
  · rw [Complex.sub_re,cis_re,cis_re,Complex.re_ofReal_mul,cis_re,
      cos_add_pi_div_two,cos_sub_cos]
    ring
  rw [Complex.sub_im,cis_im,cis_im,Complex.im_ofReal_mul,cis_im,
    sin_add_pi_div_two,sin_sub_sin]

theorem sin_difference (x y : ℝ) : |sin (x-y)| ≤ |sin x|+|sin y| := by
  rw [sin_sub]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem axis_gap (a : ℝ) :
    1/2 ≤ |sin (π/4+a)|+|sin a| ∧ 1/2 ≤ |cos (π/4+a)|+|sin a| := by
  have h1 := sin_difference (π/4+a) a
  have h2 := sin_difference (π/4+a+π/2) a
  rw [add_sub_cancel_right,sin_pi_div_four,abs_of_nonneg (by positivity : 0 ≤ √2/2)] at h1
  rw [show π/4+a+π/2-a=π/4+π/2 by ring,sin_add_pi_div_two,sin_add_pi_div_two,cos_pi_div_four,
    abs_of_nonneg (by positivity : 0 ≤ √2/2)] at h2
  have he : 1 ≤ √2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  constructor <;> linarith

theorem factor_pair {m u v : ℝ} (hu : 1 ≤ 2*m*u) (hv : 1 ≤ 2*m*v)
    (ha : 1/2 ≤ u+v) : 1 ≤ 8*m*u*v := by
  rcases le_total u v with h | h
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 4*v by linarith) (by linarith : 0 ≤ 2*m*u)]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 4*u by linarith) (by linarith : 0 ≤ 2*m*v)]

variable {m i j : ℕ}

theorem angle_bounds (hj : j < 2*m) : angle m j < π := by
  have hm : 0 < m := by omega
  unfold angle
  rw [div_lt_iff₀ (by positivity)]
  have h : (j:ℝ) < 2*m := by exact_mod_cast hj
  nlinarith [pi_pos]

theorem angle_positive (hm : 0 < m) (hj : 0 < j) : 0 < angle m j := by unfold angle;positivity
@[simp] theorem angle_zero (m : ℕ) : angle m 0 = 0 := by simp [angle]
theorem angle_m (hm : 0 < m) : angle m m = π/2 := by
  unfold angle;field_simp

theorem whole (hm : 0 < m) (j : ℕ) : 2*(m:ℝ)*angle m j = (j:ℝ)*π := by
  rw [angle,mul_div_cancel₀ _ (by positivity)]

theorem sin_lower (ho : 0 < j) (hj : j < 2*m) : 1 ≤ m*sin (angle m j) := by
  have hm : 0 < m := by omega
  have hp := angle_positive hm ho
  have hu := angle_bounds hj
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast ho
  have h2 : (j:ℝ)+1 ≤ 2*m := by exact_mod_cast (Nat.succ_le_of_lt hj)
  have hh := whole hm j
  rcases le_total (angle m j) (π/2) with h|h
  · have hw := mul_le_mul_of_nonneg_left (mul_le_sin hp.le h) (Nat.cast_nonneg m)
    apply le_trans _ hw
    rw [← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ pi_pos]
    nlinarith [pi_pos]
  rw [← sin_pi_sub (angle m j)]
  have hw := mul_le_mul_of_nonneg_left
    (mul_le_sin (sub_nonneg.mpr hu.le) (by linarith)) (Nat.cast_nonneg m)
  apply le_trans _ hw
  rw [← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ pi_pos]
  nlinarith [pi_pos]

theorem odd_bounds (hm : Odd m) (j : ℕ) :
    1 ≤ 2*(m:ℝ)*|sin (skew m j)| ∧ 1 ≤ 2*(m:ℝ)*|cos (skew m j)| := by
  obtain ⟨l,hl⟩ := hm.exists_bit1
  have hm' : 0 < m := by omega
  have hml : (m:ℝ) = 2*l+1 := by exact_mod_cast hl
  have hu : 2*(m:ℝ)*skew m j = π/2 + (l:ℝ)*π + (j:ℝ)*π := by
    rw [skew,mul_add,whole hm',hml];ring
  have hv : |sin (2*(m:ℝ)*skew m j)| = 1 := by
    rw [hu,shifted_sine,shifted_sine,sin_pi_div_two,abs_one]
  have hw := sin_many (skew m j) (2*m)
  have hx := sin_many (skew m j+π/2) (2*m)
  push_cast at hw hx
  rw [hv] at hw
  rw [mul_add,show 2*(m:ℝ)*(π/2) = (m:ℝ)*π by ring,shifted_sine,hv,sin_add_pi_div_two] at hx
  exact ⟨hw,hx⟩

theorem skew_lower (hm : Odd m) (ho : 0 < j) (hj : j < 2*m) :
    1 ≤ 8*(m:ℝ)*|sin (skew m j)| * sin (angle m j) ∧
    1 ≤ 8*(m:ℝ)*|cos (skew m j)| * sin (angle m j) := by
  have hs := sin_lower ho hj
  have hu := angle_bounds hj
  have hp := angle_positive (by omega : 0 < m) ho
  have h := axis_gap (angle m j)
  rw [abs_of_pos (sin_pos_of_pos_of_lt_pi hp hu)] at h
  exact ⟨factor_pair (odd_bounds hm j).1 (by linarith) h.1,
    factor_pair (odd_bounds hm j).2 (by linarith) h.2⟩

end Water.Precision
