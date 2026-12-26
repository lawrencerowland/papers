import Water.SlowTriplet

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! The outside readings control the amplitude on the fast branch.
The denominator is uniformly separated from zero near a quarter turn. -/

def ratio (u : ℝ) := sin (spacing*u)^2

theorem middle_spacing (hu : u ∈ Icc (99:ℝ) (199/2)) : 1/2 < ratio u := by
  have he := slope_sin (spacing*u) (π/2)
  have hi : spacing*u ≤ π/2 := by unfold spacing; nlinarith [hu.2,pi_pos]
  have hj : π/2-spacing*u < 1/40 := by
    unfold spacing
    nlinarith [hu.1,pi_le_four,pi_pos]
  rw [sin_pi_div_two,abs_of_nonpos (sub_nonpos.mpr hi),abs_le] at he
  unfold ratio
  nlinarith [he.1]

theorem ratio_change (h : u < v) : |ratio v-ratio u| ≤ (v-u)/20 := by
  have hh := square_lip (spacing*v) (spacing*u)
  rw [← mul_sub,abs_mul,abs_of_pos spacing_ok.1,abs_of_pos (sub_pos.mpr h)] at hh
  exact hh.trans (by nlinarith [spacing_ok.2])

theorem side_identity (b x y : ℝ) :
    (2*b*sin (x+y))^2+(2*b*sin (x-y))^2-2*(2*b*sin x)^2 =
    8*(b^2-(2*b*sin x)^2/2)*sin y^2 := by
  rw [sin_add,sin_sub]
  linear_combination (8*b^2*sin y^2)*(sin_sq_add_cos_sq x) +
    (8*b^2*sin x^2)*(sin_sq_add_cos_sq y)

theorem side_value (hk : Grid k) (hu : 99 ≤ u) :
    (unitShift (k+spacing) u)^2 + (unitShift (k-spacing) u)^2 - 2*(unitShift k u)^2 =
    8*((Thread.gain u)^2-(unitShift k u)^2/2)*ratio u := by
  rw [fast_site (by linarith [hk.big,spacing_ok.1]) hu,
    fast_site (by linarith [hk.big,spacing_ok.2]) hu,fast_site (by linarith [hk.big]) hu,
    add_mul,sub_mul,ratio]
  exact side_identity _ _ _

theorem grows (hu : u ∈ Icc (99:ℝ) (199/2)) (hv : v ∈ Icc (99:ℝ) (199/2))
    (h : u < v) : (Thread.gain u)^2*(1+(v-u)) < (Thread.gain v)^2 := by
  have hh : Thread.gain u < Thread.gain v := step_strict
    ⟨by linarith [hu.1],by linarith [hu.2]⟩
    ⟨by linarith [hv.1],by linarith [hv.2]⟩ (by linarith)
  have hp := (Thread.gain_bound u).1
  have he := mul_le_mul_of_nonneg_left (slopes hu (by linarith [hv.2]) h) hp
  linarith [mul_lt_mul_of_pos_right hh (hp.trans_lt hh)]

theorem power_deviation (hk : Grid k) (hu : 99 ≤ u) :
    |(Thread.gain u)^2-(unitShift k u)^2/2| ≤ (Thread.gain u)^2 := by
  rw [fast_site (by linarith [hk.big]) hu,abs_le]
  have hb : sin (k*u)^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq (k*u)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (Thread.gain u))]
  nlinarith [sq_nonneg (2*Thread.gain u*sin (k*u))]


theorem fast_unique (hk : Grid k) (hu : u ∈ Icc (99:ℝ) (199/2))
    (hv : v ∈ Icc (99:ℝ) (199/2)) (h : u < v) (he : sameTriple k u v) : False := by
  have hx := side_value hk hu.1
  have hy := side_value hk hv.1
  rw [← he.2.1,← he.2.2,← he.1] at hy
  have hi := grows hu hv h
  have hs := middle_spacing hv
  have h₀ : 0 ≤ (Thread.gain u)^2*(v-u) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h.le)
  have h₁ : (Thread.gain u)^2 * (v-u) / 2 <
      ((Thread.gain v)^2-(Thread.gain u)^2)*ratio v := by
    have hh : (Thread.gain u)^2*(v-u) < (Thread.gain v)^2-(Thread.gain u)^2 := by linarith
    exact lt_of_eq_of_lt (by ring : _ = (Thread.gain u)^2*(v-u)*(1/2))
      ((mul_le_mul_of_nonneg_left hs.le h₀).trans_lt
        (mul_lt_mul_of_pos_right hh (by linarith)))
  have h₂ := mul_le_mul (power_deviation hk hu.1) (ratio_change h) (abs_nonneg _)
    (sq_nonneg _)
  rw [← abs_mul,abs_le] at h₂
  linarith [h₂.1]

theorem triple_unique (hk : Grid k) (hu : u ∈ Icc (97:ℝ) (199/2))
    (hv : v ∈ Icc (97:ℝ) (199/2)) (he : sameTriple k u v) : u = v := by
  have go (a b : ℝ) (ha : a ∈ Icc (97:ℝ) (199/2)) (hb : b ∈ Icc (97:ℝ) (199/2))
      (h : a < b) (hh : sameTriple k a b) : False := by
    rcases le_or_gt b 99 with hl|hl
    · exact slow_unique hk spacing_ok ha.1 hl h hh
    rcases lt_or_ge a 99 with hm|hm
    · exact unlike hk spacing_ok hm hl.le hh
    exact fast_unique hk ⟨hm,ha.2⟩ ⟨hl.le,hb.2⟩ h hh
  exact le_antisymm
    (le_of_not_gt fun h => go _ _ hv hu h ⟨he.1.symm,he.2.1.symm,he.2.2.symm⟩)
    (le_of_not_gt fun h => go _ _ hu hv h he)

end Water.Track
