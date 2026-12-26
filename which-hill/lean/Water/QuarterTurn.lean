import Water.FixedGrid

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! At the threshold, the second sine is exactly the first cosine.
Away from the threshold the change in amplitude is large enough
to control the sign of the error. -/

theorem square_lip (x y : ℝ) : |sin x^2-sin y^2| ≤ 2*|x-y| := by
  rw [sq_sub_sq,abs_mul]
  have hs : |sin x+sin y| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [abs_sin_le_one x,abs_sin_le_one y])
  exact mul_le_mul hs (slope_sin x y) (abs_nonneg _) (by norm_num)

def phaseSum (k u : ℝ) := sin (k*u)^2 + sin ((k+spacing)*u)^2

theorem quarter_error (k u : ℝ) :
    |phaseSum k u-1| ≤ |u-199/2|/20 := by
  have he := square_lip ((k+spacing)*u) (k*u+π/2)
  rw [sin_add_pi_div_two,show (k+spacing)*u-(k*u+π/2)=spacing*(u-199/2) by
    unfold spacing;ring,abs_mul,abs_of_pos spacing_ok.1] at he
  rw [phaseSum,show sin (k*u)^2+sin ((k+spacing)*u)^2-1 =
    sin ((k+spacing)*u)^2-cos (k*u)^2 by linarith [sin_sq_add_cos_sq (k*u)]]
  exact he.trans (by nlinarith [spacing_ok.2,abs_nonneg (u-199/2)])

theorem product_rule (hk : Grid k) (hu : 99 ≤ u) :
    readSum k u = (2*Thread.gain u)^2 * phaseSum k u := by
  rw [readSum,fast_site (by linarith [hk.big]) hu,
    fast_site (by linarith [hk.big,spacing_ok.1]) hu,phaseSum]
  ring

theorem sum_low (hk : Grid k) (hu : u < 199/2) : readSum k u < 1 := by
  rcases le_or_gt u 99 with h|h
  · exact slow_low hk h
  have hi := step_first (show u-99 ∈ Icc (0:ℝ) (1/2) from
    ⟨by linarith,by linarith⟩)
  change 2*Thread.gain u ≤ _ at hi
  have hg : (2*Thread.gain u)^2 ≤ 1-(199/2-u) := by
    nlinarith [(Thread.gain_bound u).1]
  have he := quarter_error k u
  rw [abs_of_neg (sub_neg.mpr hu)] at he
  have hf := (abs_le.mp he).2
  have ha : 0 ≤ phaseSum k u := by unfold phaseSum;positivity
  rw [product_rule hk h.le]
  refine (mul_le_mul hg (show phaseSum k u ≤ 1+(199/2-u)/20 by linarith)
    ha (by linarith)).trans_lt ?_
  nlinarith

theorem sum_high (hk : Grid k) (hu : 199/2 < u) (hv : u ≤ 100) : 1 < readSum k u := by
  have hi := step_last (show u-99 ∈ Icc (1/2:ℝ) 1 from
    ⟨by linarith,by linarith⟩)
  change _ ≤ 2*Thread.gain u at hi
  have hg : 1+(u-199/2) ≤ (2*Thread.gain u)^2 := by nlinarith
  have he := quarter_error k u
  rw [abs_of_pos (sub_pos.mpr hu)] at he
  have hf := (abs_le.mp he).1
  rw [product_rule hk (by linarith)]
  refine lt_of_lt_of_le ?_ (mul_le_mul hg (show 1-(u-199/2)/20 ≤ phaseSum k u by linarith)
    (by linarith) (by positivity))
  nlinarith

theorem sum_edge (hk : Grid k) : readSum k (199/2) = 1 := by
  have he := quarter_error k (199/2)
  rw [sub_self,abs_zero,zero_div,abs_nonpos_iff,sub_eq_zero] at he
  rw [product_rule hk (by norm_num),Thread.half_gain,he]
  norm_num


theorem edge_open (hj : 128 ≤ x) (hne : sin (x*199) ≠ 0) :
    |unitShift x (199/2)| < 1 := by
  have hh : cos (x*(199/2)) ≠ 0 := by
    intro he
    apply hne
    rw [show x*199=2*(x*(199/2)) by ring,sin_two_mul,he,mul_zero]
  rw [fast_site hj (by norm_num),Thread.half_gain,mul_one_div,div_self (by norm_num : (2:ℝ) ≠ 0),
    one_mul]
  nlinarith [sq_pos_of_ne_zero hh,sin_sq_add_cos_sq (x*(199/2)),sq_abs (sin (x*(199/2)))]

theorem below_width (hk : Grid k) (hu : u ≤ 199/2)
    {j : ℝ} (he : j = k ∨ j = k+spacing ∨ j = k-spacing) : |unitShift j u| < 1 := by
  have ha := spacing_ok
  have hl : |j-k| ≤ spacing := by
    rw [abs_le]
    rcases he with h|h|h <;> constructor <;> linarith [ha.1]
  have hb : 128 ≤ j := by linarith [(abs_le.mp hl).1,hk.big,ha.2]
  rcases le_or_gt u 99 with h|h
  · exact slow_small hk h hl
  rcases hu.eq_or_lt with h'|h'
  · rw [h']
    apply edge_open hb
    rcases he with rfl|rfl|rfl
    · exact hk.edge
    · rw [add_mul,show spacing*199=π by unfold spacing;ring,sin_add_pi]
      exact neg_ne_zero.mpr hk.edge
    rw [sub_mul,show spacing*199=π by unfold spacing;ring,sin_sub_pi]
    exact neg_ne_zero.mpr hk.edge
  rw [fast_site hb h.le,abs_mul,abs_of_nonneg
    (mul_nonneg (by norm_num) (Thread.gain_bound u).1)]
  nlinarith [(Thread.dial_lt u).mpr h',(Thread.gain_bound u).1,abs_sin_le_one (j*u)]

theorem visible_on (hk : Grid k) (hu : u ≤ 199/2)
    {j : ℝ} (he : j = k ∨ j = k+spacing ∨ j = k-spacing) :
    |location u j⁻¹| < 1/16 := by
  have h := below_width hk hu he
  rw [unitShift,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤16)] at h
  linarith

end Water.Track
