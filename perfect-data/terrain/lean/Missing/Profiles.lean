import Missing.Negative
import Missing.Length

/-! Complete smooth profiles on the whole line. Writing them as sums
allows all the flat joins to be checked directly. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

def rise (w : ℝ) := 1-(1-w)*smoothTransition (2-4*w)

theorem rise_smooth : ContDiff ℝ ∞ rise := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold rise
  fun_prop

theorem rise_start {w : ℝ} (hw : w ≤ 1/4) : rise w = w := by
  rw [rise,smoothTransition.one_of_one_le (by linarith),mul_one,sub_sub_cancel]

theorem rise_end {w : ℝ} (hw : 1/2 ≤ w) : rise w = 1 := by
  rw [rise,smoothTransition.zero_of_nonpos (by linarith),mul_zero,sub_zero]

theorem rise_speed {w : ℝ} (hw : w < 1/2) : 0 < deriv rise w := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hd := (hs.differentiable (by simp) (2-4*w)).hasDerivAt.comp w
    (((hasDerivAt_id' w).const_mul (4:ℝ)).const_sub 2)
  have he := ((((hasDerivAt_id' w).const_sub 1).mul hd).const_sub 1).deriv
  rw [show deriv rise w = _ from he]
  simp only [Function.comp_apply,mul_one, neg_mul, one_mul,mul_neg,neg_add_rev,neg_neg]
  have h₁ := smoothTransition.pos_of_pos (show 0 < 2-4*w by linarith)
  have h₂ : 0 ≤ deriv smoothTransition (2-4*w) := smoothTransition.monotone.deriv_nonneg
  nlinarith

theorem rise_range {w : ℝ} (hw : w ∈ Icc (0:ℝ) (1/2)) : rise w ∈ Icc (0:ℝ) 1 := by
  have hx := smoothTransition.le_one (2-4*w)
  have hy := smoothTransition.nonneg (2-4*w)
  unfold rise
  constructor <;> nlinarith [hw.1,hw.2]

theorem rise_pos {w : ℝ} (hw : 0 < w) : 0 < rise w := by
  rcases le_or_gt (1/2) w with h|h
  · rw [rise_end h]; norm_num
  unfold rise
  nlinarith [smoothTransition.le_one (2-4*w),smoothTransition.nonneg (2-4*w)]

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {u v w : ℝ}

def up (x : ℝ) := W.N x + W.C (x+W.τ) - (x+W.τ)/P.k
def R (x : ℝ) := W.up x + W.up (-x) - W.z
def centre := 1+W.τ
def joint := 2*W.τ+1/2
def T (x : ℝ) := W.J x + rise (x-2*W.τ) - (x-2*W.τ) +
    W.D (W.centre-x) + W.D (x-W.centre) - rise (2-x)

theorem up_smooth : ContDiff ℝ ∞ W.up :=
  (W.N_smooth.add (W.C_smooth.comp (contDiff_id.add contDiff_const))).sub
    ((contDiff_id.add contDiff_const).div_const _)
theorem R_smooth : ContDiff ℝ ∞ W.R :=
  (W.up_smooth.add (W.up_smooth.comp contDiff_id.neg)).sub contDiff_const
theorem T_smooth : ContDiff ℝ ∞ W.T := by
  have hJ := W.J_smooth
  have hD := W.D_smooth
  have hF := rise_smooth
  unfold T
  fun_prop

theorem up_low (h : w ≤ -W.τ) : W.up w = W.N w := by
  rw [up,W.C_line (by linarith [W.tp]),add_sub_cancel_right]

theorem up_high (h : -W.τ ≤ w) : W.up w = W.C (w+W.τ) := by
  rw [up,W.N_near (by linarith [P.kpos])]
  ring

theorem up_end (h : 0 ≤ w) : W.up w = W.z := by
  rw [W.up_high (by linarith [W.τpos]),W.C_end (by linarith)]

theorem R_left (h : w ≤ 0) : W.R w = W.up w := by
  rw [R,W.up_end (neg_nonneg.mpr h),add_sub_cancel_right]

theorem R_even (w : ℝ) : W.R (-w) = W.R w := by
  rw [R,R,neg_neg,add_comm]

theorem R_zero : W.R 0 = W.z := (W.R_left le_rfl).trans (W.up_end le_rfl)

theorem R_far (hw : 1 ≤ |w|) : W.R w = -w^2 := by
  have h (v : ℝ) (hv : v ≤ -1) : W.R v = -v^2 := by
    rw [W.R_left (by linarith),W.up_low (by linarith [W.τle,P.ksmall]),W.N_far (by linarith)]
  rcases le_or_gt w 0 with he|he
  · rw [abs_of_nonpos he] at hw
    exact h w (by linarith)
  rw [abs_of_pos he] at hw
  rw [← W.R_even,h (-w) (by linarith),neg_sq]

theorem left_bounds (hw : w ∈ Icc (-1) 0) : W.R w ∈ Icc (-1) W.z := by
  rw [W.R_left hw.2]
  rcases le_total w (-W.τ) with h|h
  · rw [W.up_low h]
    refine ⟨W.le_N.mpr (W.a_lo.trans_le hw.1),?_⟩
    exact (W.N_le.mpr (h.trans_eq W.a_hi.symm)).trans W.zpos.le
  rw [W.up_high h]
  have hh := W.C_range (show w+W.τ ∈ Icc 0 W.τ from ⟨by linarith,by linarith [hw.2]⟩)
  exact ⟨le_trans (by norm_num) hh.1,hh.2⟩

theorem R_bounds (hw : w ∈ Icc (-1) 1) : W.R w ∈ Icc (-1) W.z := by
  rcases le_total w 0 with h|h
  · exact W.left_bounds ⟨hw.1,h⟩
  rw [← W.R_even]
  exact W.left_bounds ⟨by linarith [hw.2],by linarith⟩

theorem R_ceiling (w : ℝ) : W.R w ≤ W.z := by
  rcases le_or_gt 1 |w| with h|h
  · rw [W.R_far h]; linarith [sq_nonneg w,W.zpos]
  exact (W.R_bounds (abs_le.mp h.le)).2

theorem order : -1 < 2*W.τ ∧ 2*W.τ < W.joint ∧ W.joint < W.centre ∧
    W.centre < 3/2 ∧ (3:ℝ)/2 < 2 := by
  unfold joint centre
  have ht := W.τpos
  have hb := W.τle
  have hk := P.ksmall
  refine ⟨by linarith,by linarith,by linarith,by linarith,by norm_num⟩

theorem joint_eq : W.centre-W.d = W.joint := by unfold centre d joint; ring
theorem finish_eq : W.centre+W.d = 3/2 := by unfold centre d; ring

theorem T_low (hx : w ≤ 2*W.τ) : W.T w = W.J w := by
  have ho := W.order
  rw [T,rise_start (by linarith),W.D_end (by linarith [W.joint_eq]),
    W.D_start (by linarith),rise_end (by linarith)]
  ring

theorem T_first (hx : w ∈ Icc (2*W.τ) W.joint) : W.T w = rise (w-2*W.τ) := by
  have ho := W.order
  rw [T,W.J_near (by linarith [hx.1]),W.D_end (by linarith [W.joint_eq,hx.2]),
    W.D_start (w := w-W.centre) (by linarith [hx.2]),rise_end (w := 2-w) (by linarith [hx.2])]
  ring

theorem T_down (hx : w ∈ Icc W.joint W.centre) : W.T w = W.D (W.centre-w) := by
  have ho := W.order
  have he : W.joint = 2*W.τ+1/2 := rfl
  rw [T,W.J_near (by linarith [hx.1]),rise_end (by linarith [hx.1]),
    W.D_start (w := w-W.centre) (by linarith [hx.2]),rise_end (w := 2-w) (by linarith [hx.2])]
  ring

theorem T_up (hx : w ∈ Icc W.centre (3/2)) : W.T w = W.D (w-W.centre) := by
  have ho := W.order
  have he : W.joint = 2*W.τ+1/2 := rfl
  rw [T,W.J_near (by linarith [hx.1]),rise_end (by linarith [hx.1]),
    W.D_start (by linarith [hx.1]),rise_end (w := 2-w) (by linarith [hx.2])]
  ring

theorem T_last (hx : 3/2 ≤ w) : W.T w = 2-rise (2-w) := by
  have ho := W.order
  have he : W.joint = 2*W.τ+1/2 := rfl
  rw [T,W.J_near (by linarith),rise_end (by linarith),
    W.D_start (by linarith),W.D_end (by linarith [W.finish_eq])]
  ring

theorem T_before (h : w ≤ -1) : W.T w = w := by
  rw [W.T_low (by linarith [W.τpos]),W.J_far (by linarith)]
theorem T_after (h : 2 ≤ w) : W.T w = w := by
  rw [W.T_last (by linarith),rise_start (by linarith)]
  ring

end Cut

end Missing
