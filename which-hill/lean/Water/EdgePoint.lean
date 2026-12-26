import Water.EdgeTime

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! One common preliminary observation. Choose a point just inside
the left edge of the stationary bump. Even a very small displacement
to the right can uncover the same underlying level there. -/

def rim (k d : ℝ) := S (d * S (1/k))/16

theorem rim_ok (hk : Window k) (hd : 0 < d) :
    0 < rim k d ∧ rim k d ≤ 1/16 := by
  have hp : 0 < k := by linarith [hk.big]
  exact ⟨div_pos (smoothTransition.pos_of_pos (mul_pos hd
    (smoothTransition.pos_of_pos (by positivity : (0:ℝ) < 1/k)))) (by norm_num),
    div_le_div_of_nonneg_right (smoothTransition.le_one _) (by norm_num)⟩

theorem shift_range (hk : Window k) (hr : r ∈ season)
    (hd : 0 < d) (hu : 99+d ≤ readingAt r) :
    let u := tune (moment k r) (readingAt r) k⁻¹
    d*S (1/k) ≤ u-99 ∧ u-99 ≤ S (100/k) := by
  have hp : 0 < k := by linarith [hk.big]
  have he : 2 - k⁻¹/moment k r = r/k := by
    rw [moment,div_inv_eq_mul]
    field_simp;ring
  dsimp only [tune]
  rw [he,add_sub_cancel_left]
  constructor
  · exact mul_le_mul (by linarith)
      (smoothTransition.monotone (div_le_div_of_nonneg_right hr.1 hp.le))
      (smoothTransition.nonneg _) (by linarith)
  have hm := mul_le_mul_of_nonneg_right (show readingAt r-99 ≤ 1 by
    linarith [(reading_range r).2]) (smoothTransition.nonneg (r/k))
  rw [one_mul] at hm
  exact hm.trans (smoothTransition.monotone (div_le_div_of_nonneg_right hr.2 hp.le))

theorem pushed_right (hk : Window k) (hr : r ∈ season)
    (hd : 0 < d) (hu : 99+d ≤ readingAt r) :
    rim k d ≤ location (tune (moment k r) (readingAt r) k⁻¹) k⁻¹ := by
  let u := tune (moment k r) (readingAt r) k⁻¹
  obtain ⟨ha,hb⟩ := shift_range hk hr hd hu
  have hp : 0 < k := by linarith [hk.big]
  have hv : 99 ≤ u := to_right _ _ (by linarith)
  have hl : 0 ≤ k*u-k*99 := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hv hp.le)
  have hh : k*u-k*99 < 1/2 := by
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left hb hp.le).trans_lt hk.small
  have hi := slope_sin (k*u) (k*99)
  rw [hk.phase,abs_of_nonneg hl,abs_le] at hi
  have hs : 1/2 ≤ sin (k*u) := by linarith [hi.1]
  have hg : S (d*S (1/k)) ≤ Thread.gain u := smoothTransition.monotone ha
  change rim k d ≤ location u k⁻¹
  rw [rim,high_wave hv (by linarith [hk.big]),waveAt]
  linarith [mul_le_mul_of_nonneg_left hs (Thread.gain_bound u).1]


theorem one_discrepancy (hk : Window k) (hd : 0 < d) :
    ∃ p ∈ frame, foot k⁻¹ < reference p ∧
      ∀ r ∈ season, 99+d ≤ readingAt r → film (moment k r) p = foot k⁻¹ := by
  let y := rim k d - 1/16
  have hp : 0 < k := by linarith [hk.big]
  have hb : 128 ≤ k := by linarith [hk.big]
  have ht : 0 < k⁻¹ := inv_pos.mpr hp
  have hj : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨hr,hr'⟩ := rim_ok hk hd
  have hy : |y| < 1/16 := by rw [abs_lt];unfold y;constructor <;> linarith
  have hy' : |y| ≤ 1/8 := by linarith
  have ha := abs_lt.mp hy
  refine ⟨(k⁻¹,y),⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,?_,?_⟩
  · have hz : location 99 k⁻¹ = 0 := by
      rw [high_wave (by norm_num) hb,waveAt]
      simp [Thread.gain]
    rw [reference,height_near 99 hb hy',hz,sub_zero]
    exact lt_add_of_pos_right _ (mul_pos (extra_pos ⟨ht,by linarith⟩) (Echo.positive_bump hy))
  intro r h hu
  have hv := pushed_right hk h hd hu
  let u := tune (moment k r) (readingAt r) k⁻¹
  have he : bump (y-location u k⁻¹) = 0 := by
    by_contra hn
    have hi := (abs_lt.mp (bump_in hn)).1
    change rim k d ≤ location u k⁻¹ at hv
    unfold y at hi;linarith
  rw [plays (moment_bounds hk h).1,hk.dial r]
  change landscape u (k⁻¹,y) = _
  rw [height_near _ hb hy',he,mul_zero,add_zero]

end Water.Track
