import Water.Fractions

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! Why both readings must be positive. Fix one actual change and its
height first. On every sufficiently fine grid the same observation
is compatible with two frames whose percentages sum to one hundred.
One has the critical dry path, the other has no dry path. -/

def fixedRow : ℝ := 43 * π
def fixedPoint : Plane := (fixedRow⁻¹,-1/32)
def fixedValue := foot fixedRow⁻¹
def siteShare (t k : ℝ) := riseRatio k (film t (k⁻¹,0))

theorem fixed_bounds : 128 ≤ fixedRow ∧ fixedRow ≤ 172 := by
  have h := abs_sin_le_abs (x := π/6)
  rw [sin_pi_div_six,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ π/6)] at h
  unfold fixedRow;constructor <;> linarith [pi_le_four]

theorem fixed_change : fixedPoint ∈ frame ∧ fixedValue < reference fixedPoint := by
  have hj := fixed_bounds.1
  have hp : 0 < fixedRow := by linarith
  have ht := inv_pos.mpr hp
  have hh : fixedRow⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hy : |(-1/32:ℝ)| < 1/16 := by norm_num
  have hz : location 99 fixedRow⁻¹ = 0 := by
    rw [high_wave (by norm_num) hj,waveAt]
    simp [Thread.gain]
  constructor
  · exact ⟨⟨by change -2 ≤ fixedRow⁻¹;linarith,by change (-2:ℝ) ≤ -1/32;norm_num⟩,
      ⟨by change fixedRow⁻¹ ≤ 2;linarith,by change (-1/32:ℝ) ≤ 2;norm_num⟩⟩
  rw [fixedPoint,reference,height_near 99 hj (by norm_num : |(-1/32:ℝ)| ≤ 1/8),hz,sub_zero]
  exact lt_add_of_pos_right _ (mul_pos (extra_pos ⟨ht,by linarith⟩) (Echo.positive_bump hy))

theorem fixed_signal (hu : 199/2 ≤ u) (hv : u ≤ 199/2+1/512) :
    landscape u fixedPoint = fixedValue := by
  have hj := fixed_bounds
  have hp : 0 < fixedRow := by linarith [hj.1]
  have he : sin (fixedRow*(199/2)) = 1 := by
    rw [show fixedRow*(199/2) = π/2 + (2139:ℕ)*(2*π) by unfold fixedRow;push_cast;ring,
      sin_add_nat_mul_two_pi,sin_pi_div_two]
  have hs := slope_sin (fixedRow*u) (fixedRow*(199/2))
  rw [he,← mul_sub,abs_of_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hu))] at hs
  have h₁ : 1/2 ≤ sin (fixedRow*u) := by
    linarith [(abs_le.mp hs).1,mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hv) hp.le,hj.2]
  have h₂ : 1/2 ≤ Thread.gain u := by
    rw [← Thread.half_gain]
    exact smoothTransition.monotone (sub_le_sub_right hu 99)
  have hl : 1/32 ≤ location u fixedRow⁻¹ := by
    rw [high_wave (by linarith) hj.1,waveAt]
    linarith [mul_le_mul h₂ h₁ (by norm_num) (Thread.gain_bound u).1]
  have hz : bump (-1/32-location u fixedRow⁻¹) = 0 := by
    by_contra hn
    linarith [(abs_lt.mp (bump_in hn)).1]
  rw [fixedPoint,height_near u hj.1 (by norm_num : |(-1/32:ℝ)| ≤ 1/8),hz,mul_zero,add_zero]
  rfl

theorem late_frame (hu : u ∈ Icc (199/2:ℝ) (199/2+1/512)) :
    ∃ t : ℝ, fixedRow⁻¹ < t ∧ Compass.index t = u ∧ film t fixedPoint = fixedValue := by
  let s := (2*u-197)/3
  let r := arcsin s + 2*π
  have hr : 0 < r := by unfold r;linarith [neg_pi_div_two_le_arcsin s,pi_pos]
  have ht : fixedRow⁻¹ < r⁻¹ := (inv_lt_inv₀ (by linarith [fixed_bounds.1]) hr).mpr
    (by unfold r fixedRow;linarith [arcsin_le_pi_div_two s,pi_pos])
  have hi : Compass.index r⁻¹ = u := by
    rw [Compass.index,if_pos (inv_pos.mpr hr),Movie.setting,inv_inv,show r=arcsin s + 2*π by rfl,
      sin_add_two_pi,sin_arcsin (by unfold s;linarith [hu.1]) (by unfold s;linarith [hu.2])]
    unfold dial s;ring
  refine ⟨r⁻¹,ht,hi,?_⟩
  rw [Compass.full (p := fixedPoint) ht (inv_pos.mpr hr),hi]
  exact fixed_signal hu.1 hu.2


theorem cannot_ignore_zero :
    ∃ p ∈ frame, ∃ z < reference p, ∃ t : ℝ,
      film t p = z ∧ Compass.index t = 199/2 ∧ 400 ∈ floors (film t) ∧
      ∀ k : ℝ, Grid k → 2048 < k →
        locationOK (p.1/2) k ∧ locationOK (p.1/2) (k+spacing) ∧
        0 < siteShare t k ∧ 0 < siteShare t (k+spacing) ∧
        siteShare t k + siteShare t (k+spacing) = 1 ∧
        ∃ s : ℝ, film s p = z ∧ 400 ∉ floors (film s) ∧
          siteShare s k = 1 ∧ siteShare s (k+spacing) = 0 := by
  obtain ⟨t,_,ht,he⟩ := late_frame (u := 199/2) (by constructor <;> norm_num)
  refine ⟨fixedPoint,fixed_change.1,fixedValue,fixed_change.2,t,he,ht,
    (tells t).1.mpr ht.le,fun k hk hl => ?_⟩
  have hp : 0 < fixedRow := by linarith [fixed_bounds.1]
  have hd : 0 < fixedPoint.1/2 := half_pos (inv_pos.mpr hp)
  have hz : (fixedPoint.1/2)⁻¹ = 2*fixedRow := by
    change (fixedRow⁻¹/2)⁻¹ = _
    rw [inv_div,div_inv_eq_mul]
  have h₀ : max 128 (fixedPoint.1/2)⁻¹ < k := by
    rw [hz,max_lt_iff];constructor <;> linarith [fixed_bounds.2]
  have ha : locationOK (fixedPoint.1/2) k := line_position hd h₀
  have hb : locationOK (fixedPoint.1/2) (k+spacing) := line_position hd
    (by linarith [spacing_ok.1])
  have helper (s : ℝ) (h : film s fixedPoint = fixedValue) (j : ℝ)
      (hj : locationOK (fixedPoint.1/2) j) : siteShare s j = riseRatio j (tap j (Compass.index s)) := by
    rw [siteShare,measure hj hd (changed (ne_of_eq_of_ne h fixed_change.2.ne)).2]
  refine ⟨ha,hb,?_⟩
  rw [helper t he k ha,helper t he _ hb]
  obtain ⟨h₁,h₂,h₃⟩ := (pair_exact hk (index_range t)).mpr ht
  refine ⟨h₁,h₂,h₃,?_⟩
  obtain ⟨u,hu,hc,hu₁,hu₂⟩ := missed_close hk
  have hdv : π/k ≤ 1/512 := (div_le_iff₀ (by linarith)).mpr (by linarith [pi_le_four])
  obtain ⟨s,_,hs,hs'⟩ := late_frame (u := u) ⟨hu.1.le,by linarith⟩
  refine ⟨s,hs',fun h => hu.1.not_ge (hs ▸ (tells s).1.mp h),?_⟩
  rw [helper s hs' k ha,helper s hs' _ hb,hs]
  exact ⟨hu₁,hu₂⟩

end Water.Track
