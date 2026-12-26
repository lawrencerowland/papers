import Water.NoBudget

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

/-! A profile through the join sees the setting on an arbitrarily
short track, despite the obstruction for finitely many parallel cuts.
First obtain whole small intervals of distinguishable ordinates. -/

open Wrap Spiral

def separates (u v : ℝ) : Prop :=
  ∃ e > (0:ℝ), ∀ M : ℝ, ∃ k > M, 128 ≤ k ∧
    ∀ y : ℝ, |y| < e → landscape u (k⁻¹,y) ≠ landscape v (k⁻¹,y)

theorem height_near (u : ℝ) (hk : 128 ≤ k) (hy : |y| ≤ 1/8) :
    landscape u (k⁻¹,y) = foot k⁻¹ + extra k⁻¹ * bump (y-location u k⁻¹) := by
  have hx : k⁻¹ ∈ Ioc (0:ℝ) (1/128) :=
    ⟨inv_pos.mpr (by linarith),by rw [one_div];exact inv_anti₀ (by norm_num) hk⟩
  let z : ℂ := ⟨k⁻¹,y⟩
  have hh : ‖z‖ < 1/4 := by
    have hn : ‖z‖^2 = (k⁻¹)^2+y^2 := Hills.norm_formula z
    nlinarith [sq_abs y,abs_nonneg y,hx.1,hx.2]
  obtain ⟨A,ha,he⟩ := Compass.format u
  rw [ha,he,A.fibre]
  change profile3D (Last.hill (A.setting k⁻¹)) z = _
  rw [small_transfer _ hh]
  change raw (A.setting k⁻¹) (y,k⁻¹) = _
  rw [right_side _ _ hx.1.le,taper_full (by linarith : |y| ≤ 8/5),one_mul,A.row]

theorem closer (hk : 128 ≤ k) (hy : |y| ≤ 1/8)
    (hs : |y-location u k⁻¹| < 1/16)
    (hd : |y-location u k⁻¹| < |y-location v k⁻¹|) :
    landscape v (k⁻¹,y) < landscape u (k⁻¹,y) := by
  have hex : 0 < extra k⁻¹ := extra_pos ⟨inv_pos.mpr (by linarith),
    (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by norm_num;linarith)⟩
  rw [height_near _ hk hy,height_near _ hk hy]
  apply add_lt_add_left
  apply mul_lt_mul_of_pos_left _ hex
  have hu : 0 < 1-256*(y-location u k⁻¹)^2 := by
    nlinarith [sq_abs (y-location u k⁻¹),abs_nonneg (y-location u k⁻¹)]
  have h : 1-256*(y-location v k⁻¹)^2 < 1-256*(y-location u k⁻¹)^2 := by
    nlinarith [sq_abs (y-location u k⁻¹),sq_abs (y-location v k⁻¹),
      abs_nonneg (y-location u k⁻¹)]
  unfold bump
  rcases le_or_gt (1-256*(y-location v k⁻¹)^2) 0 with hn|hn
  · rw [smoothTransition.zero_of_nonpos hn];exact smoothTransition.pos_of_pos hu
  exact step_strict ⟨hn.le,by nlinarith⟩ ⟨hu.le,by nlinarith⟩ h

theorem distinct (hk : 128 ≤ k) (hy : |y| < 1/16)
    (hz : location u k⁻¹ = 0) (hd : 2*|y| < |location v k⁻¹|) :
    landscape u (k⁻¹,y) ≠ landscape v (k⁻¹,y) := by
  apply ne_of_gt
  apply closer hk (by linarith)
  · rwa [hz,sub_zero]
  rw [hz,sub_zero,abs_sub_comm]
  linarith [abs_sub_abs_le_abs_sub (location v k⁻¹) y]


open RootRidge (gain bonus gain_bound bonus_bound)

theorem later_phase (r M : ℝ) :
    ∃ L : ℝ, 4 ≤ L ∧ M < L^2 ∧ 128 ≤ L^2 ∧ sin L = sin r := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((max 128 M-r)/(2*π))
  have hh := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp hn
  let L := r+n*(2*π)
  have ha : max 128 M < L := by unfold L;linarith
  have h₁ := (le_max_left _ _).trans_lt ha
  have h₂ := (le_max_right _ _).trans_lt ha
  exact ⟨L,by linarith,by nlinarith,by nlinarith,sin_add_nat_mul_two_pi r n⟩

theorem range_amp (u : ℝ) (h : 4 ≤ L) :
    gain u/16 ≤ amplitude u L ∧ amplitude u L ≤ 5/64 := by
  have hL : 0 < L := by linarith
  have hi : L⁻¹ ≤ 1/4 := by rw [one_div];exact inv_anti₀ (by norm_num) h
  have h₁ := mul_nonneg (bonus_bound u).1 (inv_pos.mpr hL).le
  have h₂ := mul_le_mul (bonus_bound u).2 hi (inv_pos.mpr hL).le zero_le_one
  have h₃ := mul_nonneg (gain_bound u).1 h₁
  have h₄ := mul_le_of_le_one_left (by linarith : 0 ≤ 1 + bonus u * L⁻¹)
    (gain_bound u).2
  unfold amplitude
  constructor <;> linarith

theorem two_slow (hu : 97 ≤ u) (hv : v < 99) (h : u < v) : separates u v := by
  have hg : 0 < gain u := smoothTransition.pos_of_pos (by linarith : 0 < 99-u)
  refine ⟨gain u/128,by positivity,fun M => ?_⟩
  obtain ⟨L,hl,hm,hk,hs⟩ := later_phase (π/6) M
  rw [sin_pi_div_six] at hs
  have hL : 0 < L := by linarith
  have hx : 0 < location v (L^2)⁻¹ := by
    rw [low_wave hv.le hL hk,hs]
    exact mul_pos (nonzero_amp hv hL) (by norm_num)
  have ha : location v (L^2)⁻¹ < location u (L^2)⁻¹ := by
    rw [low_wave hv.le hL hk,low_wave (h.trans hv).le hL hk,hs]
    exact mul_lt_mul_of_pos_right
      ((decreasing hL) ⟨hu,(h.trans hv).le⟩ ⟨hu.trans h.le,hv.le⟩ h) (by norm_num)
  have hb : location u (L^2)⁻¹ ≤ 5/128 := by
    rw [low_wave (h.trans hv).le hL hk,hs]
    linarith [(range_amp u hl).2]
  have hc : gain u/32 ≤ location u (L^2)⁻¹ := by
    rw [low_wave (h.trans hv).le hL hk,hs]
    linarith [(range_amp u hl).1]
  refine ⟨L^2,hm,hk,fun y hy => ne_of_lt (closer hk ?_ ?_ ?_)⟩
  · linarith [(gain_bound u).2]
  · rw [abs_lt] at hy ⊢
    constructor <;> linarith [(gain_bound u).2]
  · rw [abs_lt] at hy
    rw [abs_of_neg (show y-location u (L^2)⁻¹ < 0 by linarith),abs_lt]
    constructor <;> linarith


theorem node_near (hv : 99 ≤ v) (hx : 0 ≤ x) :
    ∃ k ∈ Icc x (x+1), sin (k*v) = 0 := by
  let n := ⌈x*v/π⌉₊
  have hp : 0 < v := by linarith
  have ha := (div_le_iff₀ pi_pos).mp (Nat.le_ceil (x*v/π))
  have hb := Nat.ceil_lt_add_one (show 0 ≤ x*v/π by positivity)
  have hc := mul_lt_mul_of_pos_right hb pi_pos
  rw [add_mul,div_mul_cancel₀ _ pi_pos.ne'] at hc
  refine ⟨n*π/v,⟨(le_div_iff₀ hp).mpr ha,(div_le_iff₀ hp).mpr ?_⟩,?_⟩
  · unfold n
    linarith [pi_le_four]
  · rw [div_mul_cancel₀ _ hp.ne',sin_nat_mul_pi]

theorem mixed (hu : u < 99) (hv : 99 ≤ v) : separates u v := by
  have hg : 0 < gain u := smoothTransition.pos_of_pos (by linarith : 0 < 99-u)
  refine ⟨gain u/128,by positivity,fun M => ?_⟩
  obtain ⟨L,hl,hm,hk,hs⟩ := later_phase (π/2) M
  rw [sin_pi_div_two] at hs
  obtain ⟨k,⟨hx,hy⟩,hz⟩ := node_near hv (sq_nonneg L)
  have hk' := hk.trans hx
  have hL : 0 < L := by linarith
  have hp : 0 < k := by linarith
  have h₁ : L ≤ √k := (le_sqrt hL.le hp.le).mpr hx
  have h₂ : √k ≤ L+1 :=
    (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  have hc : cos L = 0 := by nlinarith [sin_sq_add_cos_sq L]
  have hi : 1/2 ≤ sin (√k) := by
    have hb : 1-(√k-L)^2/2 ≤ cos (√k-L) := one_sub_sq_div_two_le_cos
    rw [cos_sub,hs,hc] at hb
    nlinarith
  have hj : gain u/32 ≤ location u k⁻¹ := by
    have he := low_wave hu.le (sqrt_pos_of_pos hp)
      (show 128 ≤ (√k)^2 by rwa [sq_sqrt hp.le])
    rw [sq_sqrt hp.le] at he
    rw [he]
    linarith [mul_le_mul (range_amp u (hl.trans h₁)).1 hi (by norm_num)
      (nonzero_amp hu (sqrt_pos_of_pos hp)).le]
  have hv' : location v k⁻¹ = 0 := by rw [high_wave hv hk',waveAt,hz];ring
  refine ⟨k,hm.trans_le hx,hk',fun y h => (distinct hk' ?_ hv' ?_).symm⟩
  · linarith [(gain_bound u).2]
  · linarith [le_abs_self (location u k⁻¹)]


theorem two_samples (a b : ℝ) : |sin b|/2 ≤ |sin a| ∨ |sin b|/2 ≤ |sin (a+b)| := by
  have hs : |sin b| ≤ |sin (a+b)|+|sin a| := by
    conv_lhs => rw [show b = (a+b)-a by ring,sin_sub]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
  by_cases h : |sin b|/2 ≤ |sin a|
  · exact Or.inl h
  exact Or.inr (by linarith)

theorem gap_sin (hu : 99 ≤ u) (hv : v ≤ 100) (h : u < v) :
    0 < |sin (π/u*v)| := by
  have hp : 0 < u := by linarith
  have hh : π < π/u*v := by
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ hp).mpr (mul_lt_mul_of_pos_left h pi_pos)
  have hm : π/u*v < 2*π := by
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hp).mpr
    nlinarith [mul_lt_mul_of_pos_left (show v < 2*u by linarith) pi_pos]
  have hi := sin_pos_of_pos_of_lt_pi (show 0 < π/u*v-π by linarith) (by linarith)
  rw [sin_sub,cos_pi,sin_pi] at hi
  exact abs_pos.mpr (by linarith)

theorem consecutive (hu : 99 ≤ u) (v M : ℝ) :
    ∃ k > M, 128 ≤ k ∧ sin (k*u) = 0 ∧ |sin (π/u*v)|/2 ≤ |sin (k*v)| := by
  obtain ⟨k,⟨hk,_⟩,hs⟩ := node_near hu
    (show 0 ≤ max 128 (M+1) by exact le_trans (by norm_num) (le_max_left ..))
  have h₁ := (le_max_left ..).trans hk
  have h₂ := (le_max_right ..).trans hk
  have hp : 0 < u := by linarith
  have hh : 0 < π/u := by positivity
  rcases two_samples (k*v) (π/u*v) with he|he
  · exact ⟨k,by linarith,h₁,hs,he⟩
  refine ⟨k+π/u,by linarith,by linarith,?_,by rwa [add_mul]⟩
  rw [add_mul,div_mul_cancel₀ _ hp.ne',sin_add_pi,hs,neg_zero]

theorem two_fast (hu : 99 ≤ u) (hv : v ≤ 100) (h : u < v) : separates u v := by
  have hg : 0 < Thread.gain v := smoothTransition.pos_of_pos (by linarith : 0 < v-99)
  have hp := gap_sin hu hv h
  refine ⟨min (1/16) (Thread.gain v*|sin (π/u*v)|/32),by positivity,fun M => ?_⟩
  obtain ⟨k,hm,hk,h₁,h₂⟩ := consecutive hu v M
  refine ⟨k,hm,hk,fun y hy => ?_⟩
  rw [lt_min_iff] at hy
  refine distinct hk hy.1 ?_ ?_
  · rw [high_wave hu hk,waveAt,h₁];ring
  · rw [high_wave (hu.trans h.le) hk,waveAt,abs_div,abs_mul,abs_of_pos hg,
      abs_of_pos (by norm_num : (0:ℝ)<8)]
    linarith [mul_le_mul_of_nonneg_left h₂ hg.le]

theorem different (hu : u ∈ Icc (97:ℝ) 100) (hv : v ∈ Icc (97:ℝ) 100)
    (h : u < v) : separates u v := by
  rcases lt_or_ge v 99 with hx|hx
  · exact two_slow hu.1 hx h
  rcases lt_or_ge u 99 with hy|hy
  · exact mixed hy hx
  exact two_fast hy hv.2 h

end Water.Track
