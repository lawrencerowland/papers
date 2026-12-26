import Water.MarkedPair

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! A third preselected reading on the other side of the middle
frequency separates the slow branch, including the setting 98. -/

def sameAt (d k u v : ℝ) : Prop :=
    (unitShift k u)^2 = (unitShift k v)^2 ∧
    (unitShift (k+d) u)^2 = (unitShift (k+d) v)^2 ∧
    (unitShift (k-d) u)^2 = (unitShift (k-d) v)^2

def sameTriple := sameAt spacing

theorem symmetric_rows (hk : Grid k) (hd : d ∈ Ioo (0:ℝ) (1/40)) :
    0 < |sin (√(k+d))| ∧ |sin (√(k+d))| < |sin (√(k-d))| := by
  have hs := hd
  have ha : 0 < k-d := by linarith [hk.big,hs.2]
  have hb : 0 < k := by linarith [hk.big]
  have hc : 0 < k+d := by linarith [hs.1]
  let A := √(k-d)
  let B := √k
  let C := √(k+d)
  have hab : A < B := Real.sqrt_lt_sqrt ha.le (by linarith [hs.1])
  have hbc : B < C := Real.sqrt_lt_sqrt hb.le (by linarith [hs.1])
  have h₁ : A^2 = k-d := sq_sqrt ha.le
  have h₂ : B^2 = k := sq_sqrt hb.le
  have h₃ : C^2 = k+d := sq_sqrt hc.le
  have hp : 1 ≤ A := (le_sqrt zero_le_one ha.le).mpr (by linarith [hk.big,hs.2])
  have ht : B-A < 1 := by nlinarith [hs.2]
  have hd : C-B < B-A := by
    have hx : 0 < B+A := by linarith
    apply lt_of_mul_lt_mul_right _ hx.le
    nlinarith [mul_pos (sub_pos.mpr hbc) (sub_pos.mpr (hab.trans hbc))]
  have hv := strictMonoOn_sin (show C-B ∈ Icc (-(π/2)) (π/2)
      from ⟨by linarith [half_turn],by linarith [half_turn]⟩)
    (show B-A ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [half_turn],by linarith [half_turn]⟩) hd
  have hr := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hbc) (by linarith [half_turn])
  have hm := hr.trans hv
  have hb' : sin B = 0 := hk.still
  have hw : |cos B| = 1 := by nlinarith [sin_sq_add_cos_sq B,sq_abs (cos B),abs_nonneg (cos B)]
  rw [sin_sub,hb',mul_zero,sub_zero] at hr
  rw [sin_sub,sin_sub,hb',mul_zero,sub_zero,zero_mul,zero_sub] at hv
  have hz := abs_of_pos hr
  rw [abs_mul,hw,mul_one] at hz
  change 0 < |sin C| ∧ |sin C| < |sin A|
  rw [hz]
  rw [sin_sub,hb',zero_mul,zero_sub] at hm
  have hy := abs_of_pos hm
  rw [abs_neg,abs_mul,hw,one_mul] at hy
  rwa [hy,and_iff_right hr]

theorem swing_abs (hk : 128 ≤ k) (hu : u ≤ 99) :
    |unitShift k u| = 16*amplitude u (√k) * |sin (√k)| := by
  have hs := range_amp u (show 4 ≤ √k from
    (le_sqrt (by norm_num) (by linarith)).mpr (by linarith))
  rw [unitShift,slow_at hu hk,abs_mul,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ)≤16),
    abs_of_nonneg (by linarith [hs.1,(RootRidge.gain_bound u).1] : 0 ≤ amplitude u (√k)),
    mul_assoc]


theorem lopsided (hk : Grid k) (hd : d ∈ Ioo (0:ℝ) (1/40)) (hu : u < 99) :
    (unitShift (k+d) u)^2 < (unitShift (k-d) u)^2 := by
  have hs := hd
  have ha : 128 ≤ k-d := by linarith [hk.big,hs.2]
  have hb : 128 ≤ k+d := by linarith [hk.big,hs.1]
  have hi := sqrt_pos_of_pos (show 0 < k+d by linarith)
  have hj := sqrt_pos_of_pos (show 0 < k-d by linarith)
  have he : amplitude u (√(k+d)) ≤ amplitude u (√(k-d)) := by
    unfold amplitude
    have hh := inv_anti₀ hj (sqrt_le_sqrt (by linarith [hs.1] : k-d ≤ k+d))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hh (RootRidge.bonus_bound u).1) _)
      (RootRidge.gain_bound u).1) (by norm_num)
  have hg : |unitShift (k+d) u| < |unitShift (k-d) u| := by
    rw [swing_abs hb hu.le,swing_abs ha hu.le]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ)≤16)) (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (symmetric_rows hk hd).2 (mul_pos (by norm_num) (nonzero_amp hu hj)))
  nlinarith [abs_nonneg (unitShift (k+d) u),sq_abs (unitShift (k+d) u),
    sq_abs (unitShift (k-d) u)]

theorem slow_unique (hk : Grid k) (hd : d ∈ Ioo (0:ℝ) (1/40)) (hu : 97 ≤ u) (hv : v ≤ 99) (h : u < v)
    (he : sameAt d k u v) : False := by
  have hh : 128 ≤ k+d := by linarith [hk.big,hd.1]
  have hs : |unitShift (k+d) v| < |unitShift (k+d) u| := by
    rw [swing_abs hh hv,swing_abs hh (h.le.trans hv)]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ((decreasing (sqrt_pos_of_pos
      (show 0 < k+d by linarith))) ⟨hu,h.le.trans hv⟩ ⟨hu.trans h.le,hv⟩ h)
      (by norm_num)) (symmetric_rows hk hd).1
  nlinarith [he.2.1,abs_nonneg (unitShift (k+d) v),sq_abs (unitShift (k+d) u),
    sq_abs (unitShift (k+d) v)]

theorem unlike (hk : Grid k) (hd : d ∈ Ioo (0:ℝ) (1/40)) (hu : u < 99) (hv : 99 ≤ v)
    (he : sameAt d k u v) : False := by
  have hz := he.1
  rw [slow_zero hk hu.le,fast_site (by linarith [hk.big]) hv] at hz
  have hh : 2*Thread.gain v*sin (k*v) = 0 := by nlinarith
  have hs := lopsided hk hd hu
  have h₁ : 128 ≤ k-d := by linarith [hk.big,hd.2]
  have h₂ : 128 ≤ k+d := by linarith [hk.big,hd.1]
  rw [he.2.1,he.2.2,fast_site h₂ hv,fast_site h₁ hv,
    add_mul,sub_mul,sin_add,sin_sub] at hs
  have hx := congrArg (fun z => z*cos (d*v)) hh
  have hi : 2*Thread.gain v*(sin (k*v)*cos (d*v)+cos (k*v)*sin (d*v)) =
      -(2*Thread.gain v*(sin (k*v)*cos (d*v)-cos (k*v)*sin (d*v))) := by
    linarith
  rw [hi,neg_sq] at hs
  exact (lt_irrefl _ hs)

end Water.Track
