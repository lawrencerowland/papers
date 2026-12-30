import Missing.Scale

/-! An explicit smooth ridge on the fixed square. The cross term uses
the old two-summit track to place the summits. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open Paired.Sard Paired.Layout Metric
variable {E : Set ℝ} {x y u v : ℝ}

namespace Plan
variable (P : Plan E)

def firstSide (x : ℝ) := (P.D₀*x)^2
def cap (x : ℝ) := (2-(x-1)^2)*P.D₀^2
def outer (x : ℝ) := P.D₀*(3/2-x)
def climb := mix (1/4) (3/4) P.firstSide P.cap
def side := mix (11/10) (5/4) P.climb P.outer
def U (x : ℝ) := P.side |x|

theorem firstSide_smooth : ContDiff ℝ ∞ P.firstSide := by unfold firstSide; fun_prop
theorem cap_smooth : ContDiff ℝ ∞ P.cap := by unfold cap; fun_prop
theorem outer_smooth : ContDiff ℝ ∞ P.outer := by unfold outer; fun_prop
theorem climb_smooth : ContDiff ℝ ∞ P.climb := mix_smooth _ _ P.firstSide_smooth P.cap_smooth
theorem side_smooth : ContDiff ℝ ∞ P.side := mix_smooth _ _ P.climb_smooth P.outer_smooth

theorem climb_near (hx : 3/4 < x) : P.climb =ᶠ[𝓝 x] P.cap := mix_right (by norm_num) hx
theorem cap_deriv (x : ℝ) : deriv P.cap x = -(2*(x-1))*P.D₀^2 := by
  have hd := (((((hasDerivAt_id' x).sub_const 1).pow 2).const_sub 2).mul_const (P.D₀^2)).deriv
  simpa only [cap,Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hd

theorem rising (hx : x ∈ Ioo (0:ℝ) 1) : 0 < deriv P.side x := by
  have hd := P.Dpos
  rw [(show P.side =ᶠ[𝓝 x] P.climb from mix_left (by norm_num)
    (by linarith [hx.2])).deriv_eq]
  have ht : 0 < deriv P.firstSide x := by
    have he := (((hasDerivAt_id' x).const_mul P.D₀).pow 2).deriv
    rw [show deriv P.firstSide x = _ from he]
    have := hx.1
    positivity
  rcases lt_or_ge x (1/4) with h|h
  · rwa [(show P.climb =ᶠ[𝓝 x] P.firstSide from mix_left (by norm_num) h).deriv_eq]
  have hh : 0 < deriv P.cap x := by
    rw [P.cap_deriv]
    exact mul_pos (by linarith [hx.2]) (by positivity)
  rcases lt_or_ge (3/4) x with h'|h'
  · rwa [(P.climb_near h').deriv_eq]
  refine mix_increasing (by norm_num : (1:ℝ)/4 < 3/4)
    (P.firstSide_smooth.differentiable (by simp) _) (P.cap_smooth.differentiable (by simp) _)
    ht hh ?_
  rw [firstSide,cap,mul_pow,mul_comm (P.D₀^2)]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem falling (hx : 1 < x) : deriv P.side x < 0 := by
  have hn : deriv P.climb x < 0 := by
    rw [(P.climb_near (by linarith : 3/4 < x)).deriv_eq,P.cap_deriv]
    exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos P.Dpos)
  rcases lt_or_ge x (11/10) with h|h
  · rwa [(show P.side =ᶠ[𝓝 x] P.climb from mix_left (by norm_num) h).deriv_eq]
  have ho : deriv P.outer x < 0 := by
    have hh := (((hasDerivAt_id' x).const_sub (3/2)).const_mul P.D₀).deriv
    rw [show deriv P.outer x = _ from hh]
    linarith [P.Dpos]
  rcases lt_or_ge (5/4) x with h'|h'
  · rwa [(show P.side =ᶠ[𝓝 x] P.outer from mix_right (by norm_num) h').deriv_eq]
  refine mix_decreasing (by norm_num : (11:ℝ)/10 < 5/4)
    (P.climb_smooth.differentiable (by simp) _) (P.outer_smooth.differentiable (by simp) _)
    hn ho ?_
  rw [(P.climb_near (by linarith : 3/4 < x)).eq_of_nhds,outer,cap]
  calc
    _ ≤ P.D₀*1 := mul_le_mul_of_nonneg_left (by linarith) P.Dpos.le
    _ ≤ 1*P.D₀^2 := by nlinarith [P.wide]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem U_near (hx : |x| ≤ 1/4) : P.U x = (P.D₀*x)^2 := by
  rw [U,side,mix_low (by norm_num) (by linarith),climb,mix_low (by norm_num) hx,firstSide,
    mul_pow,sq_abs,← mul_pow]

theorem U_far (hx : 5/4 ≤ x) : P.U x = P.D₀*(3/2-x) := by
  rw [U,abs_of_pos (by linarith),side,mix_high (by norm_num) hx,outer]

theorem U_smooth : ContDiff ℝ ∞ P.U := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (P.firstSide_smooth.contDiffAt (x := 0)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds (by norm_num : -(1:ℝ)/4 < 0)
      (by norm_num : (0:ℝ) < 1/4)] with x hx using
      P.U_near (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩)
  rcases lt_or_gt_of_ne hx with h|h
  · apply (P.side_smooth.comp contDiff_id.neg).contDiffAt.congr_of_eventuallyEq
    filter_upwards [ge_mem_nhds h] with t ht
    simp [U,abs_of_nonpos ht]
  apply P.side_smooth.contDiffAt.congr_of_eventuallyEq
  filter_upwards [le_mem_nhds h] with t ht
  rw [U,abs_of_nonneg ht]

theorem side_top : P.side 1 = P.B₀ := by
  rw [side,mix_low (by norm_num) (by norm_num),climb,mix_high (by norm_num) (by norm_num),cap,B₀]
  ring

theorem up : StrictMonoOn P.side (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) P.side_smooth.continuous.continuousOn
  rw [interior_Icc]
  exact fun _ hx => P.rising hx

theorem down : StrictAntiOn P.side (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) P.side_smooth.continuous.continuousOn
  rw [interior_Ici]
  exact fun _ hx => P.falling hx

theorem U_bound (x : ℝ) : P.U x ≤ P.B₀ := by
  rw [U, ← P.side_top]
  rcases le_total |x| 1 with h|h
  · exact P.up.monotoneOn ⟨abs_nonneg _,h⟩ (by norm_num) h
  exact P.down.antitoneOn (by norm_num) h h

theorem U_axis (h : |x| ≤ 1) (ht : 1 ≤ |P.D₀*x|) : 1 ≤ P.U x := by
  by_cases hh : |x| ≤ 1/4
  · rw [P.U_near hh]
    nlinarith [sq_abs (P.D₀*x)]
  have hu : P.U (1/4) ≤ P.U x :=
    P.up.monotoneOn (by norm_num) ⟨abs_nonneg x,h⟩ (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/4)]; linarith)
  rw [P.U_near (by norm_num)] at hu
  nlinarith [P.wide]

end Plan

theorem tape_pos (hx : x ∈ Ioo (-2:ℝ) 2) : 0 < taper x :=
  smoothTransition.pos_of_pos (by nlinarith [hx.1,hx.2])

theorem tape_off (hx : 2 ≤ |x|) : taper x = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x])

theorem tape_le (x : ℝ) : taper x ≤ 1 := smoothTransition.le_one _

theorem tape_at (hx : |x| < 8/5) : taper =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [continuous_abs.continuousAt (ge_mem_nhds hx)] with t ht
  exact taper_full ht

theorem tape_sign {p : ℝ} (hp : |p| ≤ 1) (x : ℝ) :
    deriv taper x * (x-p) ≤ 0 := by
  by_cases hx : |x| < 8/5
  · rw [(tape_at hx).deriv_eq,deriv_const,zero_mul]
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hd := ((hs.differentiable (by simp) (25/36*(4-x^2))).hasDerivAt.comp x
    ((((hasDerivAt_id' x).pow 2).const_sub 4).const_mul (25/36))).deriv
  have hh : 0 ≤ x * (x-p) := by
    have hl := abs_le.mp hp
    rcases le_abs.mp (le_of_not_gt hx) with h|h
    · exact mul_nonneg (by linarith) (by linarith [hl.2])
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hl.1])
  rw [show deriv taper x = _ from hd]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  have hb := mul_nonneg
    (show 0 ≤ deriv smoothTransition (25/36*(4-x^2)) from smoothTransition.monotone.deriv_nonneg) hh
  nlinarith only [hb]

theorem track_near (h : |x| ≤ 1/4) : track x = 0 := by
  have hh := abs_le.mp h
  rw [track,spot_zero (y := x-1) (by linarith [hh.2,neg_le_abs (x-1)]),
    spot_zero (y := x+1) (by linarith [hh.1,le_abs_self (x+1)]),sub_self]

theorem track_far (h : 5/4 ≤ x) : track x = 0 :=
  track_off (by linarith) (by linarith [le_abs_self (x-1)])

end Missing
