import Water.NoisyMap

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! A definite margin in the sum of two normalised heights.
This bound is independent of the chosen grid. -/

theorem half_increment (hd : 0 < d) (hx : 0 ≤ x) (hy : x+d ≤ 1/2) :
    d*S d ≤ S (x+d)-S x := by
  have hm : S d ≤ S (x+d) := smoothTransition.monotone (by linarith)
  have hz := smoothTransition.nonneg x
  have hi : S x * (1+2*d) ≤ S (x+d) := by
    rcases hx.eq_or_lt with rfl|hp
    · rw [smoothTransition.zero,zero_mul];exact smoothTransition.nonneg _
    have hh := step_below hp hy (by linarith)
    rwa [add_sub_cancel_left] at hh
  have hl : S x ≤ S (x+d)*(1-d) := by
    calc
      _ ≤ S x * ((1+2*d)*(1-d)) := le_mul_of_one_le_right hz (by nlinarith)
      _ = S x * (1+2*d)*(1-d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hi (by linarith)
  linarith [mul_le_mul_of_nonneg_left hm hd.le]

theorem full_increment (hd : 0 < d) (hx : 0 ≤ x) (hy : y ≤ 1) (h : x+2*d ≤ y) :
    d*S d ≤ S y-S x := by
  rcases le_total (x+d) (1/2) with hl|hl
  · have hh : S (x+d) ≤ S y := smoothTransition.monotone (by linarith)
    linarith [half_increment hd hx hl]
  have hh : S (1-y+d) ≤ S (1-x) := smoothTransition.monotone (by linarith)
  have hi := half_increment hd (sub_nonneg.mpr hy) (by linarith)
  rw [reflected_step y] at hi
  rw [reflected_step x] at hh
  linarith

def cushion (m : ℝ) : ℝ := (m/4)*S (m/4)

theorem cushion_pos (hd : 0 < d) : 0 < cushion d :=
  mul_pos (by positivity) (smoothTransition.pos_of_pos (by positivity))

theorem slow_clearance (hk : Grid k) (hu : u ≤ 99) : readSum k u ≤ 1/2 := by
  let j := k+spacing
  have hj : 128 ≤ j := by unfold j;linarith [hk.big,spacing_ok.1]
  have hh : 0 < k := by linarith [hk.big]
  have hp : 0 < j := by linarith
  have hi : 4 ≤ √j := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hl : √k ≤ √j := Real.sqrt_le_sqrt (by unfold j;linarith [spacing_ok.1])
  have h₀ : √j - √k ≤ 1/4 := by
    nlinarith [Real.sq_sqrt hp.le,Real.sq_sqrt hh.le,Real.sqrt_nonneg k,
      show j-k ≤ 1/40 by unfold j;linarith [spacing_ok.2]]
  have hs := slope_sin (√j) (√k)
  rw [hk.still,sub_zero,abs_of_nonneg (sub_nonneg.mpr hl)] at hs
  obtain ⟨ha,hb⟩ := range_amp u hi
  have hx : |unitShift j u| ≤ 5/16 := by
    rw [unitShift,slow_at hu hj,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 16),
      abs_of_nonneg (show 0 ≤ amplitude u (√j) by
        linarith [(RootRidge.gain_bound u).1])]
    linarith [mul_le_mul hb (hs.trans h₀) (abs_nonneg _) (by norm_num)]
  rw [readSum,slow_zero hk hu]
  change (0:ℝ)^2 + (unitShift j u)^2 ≤ _
  nlinarith [sq_abs (unitShift j u),abs_nonneg (unitShift j u)]

theorem room_left (hk : Grid k) (hd : d ∈ Ioc (0:ℝ) (1/2)) (hu : u ≤ 199/2-d) :
    readSum k u ≤ 1-d/2 := by
  rcases le_or_gt u 99 with h|h
  · linarith [slow_clearance hk h,hd.2]
  have hi := step_first (show u-99 ∈ Icc (0:ℝ) (1/2) from
    ⟨by linarith,by linarith [hd.1]⟩)
  change 2*Thread.gain u ≤ _ at hi
  have hg : (2*Thread.gain u)^2 ≤ 1-(199/2-u) := by
    nlinarith [(Thread.gain_bound u).1,hd.1]
  have he := quarter_error k u
  rw [abs_of_neg (by linarith [hd.1] : u-199/2 < 0)] at he
  have hf := (abs_le.mp he).2
  have ha : 0 ≤ phaseSum k u := by unfold phaseSum;positivity
  rw [product_rule hk h.le]
  refine (mul_le_mul hg (show phaseSum k u ≤ 1+(199/2-u)/20 by linarith)
    ha (by linarith)).trans ?_
  nlinarith [hd.1]


theorem ample_sum (hk : Grid k) (hd : d ∈ Ioc (0:ℝ) (1/2)) (hu : u ≤ 199/2-d) :
    1+cushion d ≤ riseRatio k (tap k u)+riseRatio (k+spacing) (tap (k+spacing) u) := by
  have hc := room_left hk hd hu
  unfold readSum unitShift at hc
  have hx := full_increment (d := d/4) (by linarith [hd.1])
    (x := 256*(location u k⁻¹)^2) (by positivity)
    (y := 1-256*(location u (k+spacing)⁻¹)^2) (by nlinarith) (by linarith)
  rw [riseRatio_val (by linarith [hk.big] : 128 ≤ k),
    riseRatio_val (by linarith [hk.big,spacing_ok.1] : 128 ≤ k+spacing),
    bump,bump,reflected_step,cushion]
  linarith

theorem small_sum (hk : Grid k) (hu : 199/2 < u) (hv : u ≤ 100) :
    riseRatio k (tap k u)+riseRatio (k+spacing) (tap (k+spacing) u) ≤ 1 := by
  have hi := sum_high hk hu hv
  unfold readSum unitShift at hi
  rw [riseRatio_val (by linarith [hk.big] : 128 ≤ k),
    riseRatio_val (by linarith [hk.big,spacing_ok.1] : 128 ≤ k+spacing),
    bump,bump,reflected_step]
  have hh : S (1-256*(location u (k+spacing)⁻¹)^2) ≤ S (256*(location u k⁻¹)^2) :=
    smoothTransition.monotone (by linarith)
  linarith

/-- Same absolute error budget in metres at both spots. -/
def tolerance (k m : ℝ) : ℝ := cushion m/8 * min (extra k⁻¹) (extra (k+spacing)⁻¹)

theorem base_height (hk : 128 ≤ k) : 0 < extra k⁻¹ :=
  extra_pos ⟨inv_pos.mpr (by linarith),
    (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by norm_num;linarith)⟩

theorem tolerance_pos (hk : Grid k) (hd : 0 < d) : 0 < tolerance k d :=
  mul_pos (div_pos (cushion_pos hd) (by norm_num))
    (lt_min (base_height (by linarith [hk.big]))
      (base_height (by linarith [hk.big,spacing_ok.1])))

theorem error_share (hk : 128 ≤ k)
    (hh : |a-b| ≤ cushion d/8 * extra k⁻¹) :
    |riseRatio k a-riseRatio k b| ≤ cushion d/8 := by
  rw [riseRatio,riseRatio,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (base_height hk)]
  exact (div_le_iff₀ (base_height hk)).mpr hh

theorem reliable (hk : Grid k) (hd : d ∈ Ioc (0:ℝ) (1/2))
    (hu : u ∈ Icc (97:ℝ) 100) (hg : u ≤ 199/2-d ∨ 199/2 < u)
    (ha : |a-tap k u| ≤ tolerance k d) (hb : |b-tap (k+spacing) u| ≤ tolerance k d) :
    u ≤ 199/2 ↔ 1+cushion d/2 ≤ riseRatio k a+riseRatio (k+spacing) b := by
  have hp := cushion_pos hd.1
  have hj : 0 ≤ cushion d/8 := by positivity
  have h₁ := abs_le.mp (error_share (by linarith [hk.big] : 128 ≤ k)
    (ha.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hj)))
  have h₂ := abs_le.mp (error_share (by linarith [hk.big,spacing_ok.1] : 128 ≤ k+spacing)
    (hb.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hj)))
  rcases hg with h|h
  · exact iff_of_true (by linarith [hd.1]) (by linarith [h₁.1,h₂.1,ample_sum hk hd h])
  exact iff_of_false h.not_ge (by linarith [h₁.2,h₂.2,small_sum hk h hu.2])


theorem two_with_error (p : Plane) (hp : 0 < p.1) :
    ∃ k : ℝ, Grid k ∧ locationOK (p.1/2) k ∧ locationOK (p.1/2) (k+spacing) ∧
      ∀ m ∈ Ioc (0:ℝ) (1/2), 0 < tolerance k m ∧
      ∀ t : ℝ, film t p ≠ reference p →
        (Compass.index t ≤ 199/2-m ∨ 199/2 < Compass.index t) →
      ∀ a b : ℝ, |a-film t (k⁻¹,0)| ≤ tolerance k m →
        |b-film t ((k+spacing)⁻¹,0)| ≤ tolerance k m →
        (400 ∈ floors (film t) ↔ 1+cushion m/2 ≤ riseRatio k a + riseRatio (k+spacing) b) := by
  have hd := half_pos hp
  obtain ⟨k,hk,h₁,h₂,_⟩ := grid_sites hd
  refine ⟨k,hk,h₁,h₂,fun m hm => ⟨tolerance_pos hk hm.1,fun t ht hg a b ha hb => ?_⟩⟩
  rw [measure h₁ hd (changed ht).2] at ha
  rw [measure h₂ hd (changed ht).2] at hb
  exact (tells t).1.trans (reliable hk hm (index_range t) hg ha hb)

end Water.Track
