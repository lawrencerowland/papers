import Missing.Blend

/-! Negative-height portions of the two profiles, written as inverse times.
A single cumulative bump transports length between them. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

variable {E : Set ℝ} {z w : ℝ}

def bend : ℝ → ℝ := mix (-9/10) (-3/4) (fun y => -√(-y)) id

theorem bend_smooth : ContDiff ℝ ∞ bend := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  rcases lt_or_ge (-3/4) y with h|h
  · exact contDiffAt_id.congr_of_eventuallyEq (mix_right (by norm_num : (-9:ℝ)/10 < -3/4) h)
  have hn : -y ≠ 0 := by linarith
  have hF : ContDiffAt ℝ ∞ (fun y => -√(-y)) y :=
    (contDiffAt_id.neg.sqrt hn).neg
  exact hF.add ((ramp_smooth _ _).contDiffAt.mul (contDiffAt_id.sub hF))

theorem bend_eq (h : -3/4 ≤ z) : bend z = z :=
  mix_high (F := fun y => -√(-y)) (G := id) (by norm_num : (-9:ℝ)/10 < -3/4) h

theorem bend_speed (z : ℝ) : 0 < deriv bend z := by
  have hab : (-9:ℝ)/10 < -3/4 := by norm_num
  rcases lt_or_ge (-3/4) z with h|h
  · rw [(show bend =ᶠ[𝓝 z] id from mix_right hab h).deriv_eq]
    simp
  have hz : 0 < -z := by linarith
  have hD : HasDerivAt (fun y => -√(-y)) (-(-1/(2*√(-z)))) z :=
    ((hasDerivAt_id' z).neg.sqrt hz.ne').neg
  have hp : 0 < deriv (fun y => -√(-y)) z := by rw [hD.deriv,neg_div,neg_neg]; positivity
  rcases lt_or_ge z (-9/10) with h'|h'
  · rw [(show bend =ᶠ[𝓝 z] fun y => -√(-y) from mix_left hab h').deriv_eq]
    exact hp
  refine mix_increasing hab hD.differentiableAt differentiableAt_id hp (by simp) ?_
  change -√(-z) ≤ z
  nlinarith [Real.sq_sqrt hz.le, Real.sqrt_nonneg (-z)]

def bump := ramp (-2/3) (-1/3)

theorem bump_smooth : ContDiff ℝ ∞ bump := ramp_smooth _ _
theorem bump_low (h : z ≤ -2/3) : bump z = 0 := before (by norm_num) h
theorem bump_high (h : -1/3 ≤ z) : bump z = 1 := after (by norm_num) h

namespace Plan
variable (P : Plan E)

def A := mix (-1/4) (-1/8) bend (fun y => P.k*y)

theorem A_smooth : ContDiff ℝ ∞ P.A := mix_smooth _ _ bend_smooth (by fun_prop)
theorem A_start (h : z ≤ -9/10) : P.A z = -√(-z) := by
  rw [A,mix_low (by norm_num) (by linarith),bend,mix_low (by norm_num) h]
theorem A_end (h : -1/8 ≤ z) : P.A z = P.k*z :=
  mix_high (F := bend) (G := fun y => P.k*y) (by norm_num : (-1:ℝ)/4 < -1/8) h
theorem A_mid (hl : -3/4 < z) (hr : z < -1/4) : deriv P.A z = 1 := by
  have hh : P.A =ᶠ[𝓝 z] id := by
    filter_upwards [Icc_mem_nhds hl hr] with t ht
    rw [A,mix_low (by norm_num) ht.2,bend_eq ht.1,id_eq]
  rw [hh.deriv_eq]; simp

theorem A_speed (z : ℝ) : 0 < deriv P.A z := by
  have hab : (-1:ℝ)/4 < -1/8 := by norm_num
  rcases lt_or_ge z (-1/4) with h|h
  · rw [(show P.A =ᶠ[𝓝 z] bend from mix_left hab h).deriv_eq]
    exact bend_speed _
  have hD : HasDerivAt (fun z => P.k*z) (P.k*1) z := (hasDerivAt_id' z).const_mul _
  rcases lt_or_ge (-1/8) z with h'|h'
  · rw [(show P.A =ᶠ[𝓝 z] fun t => P.k*t from mix_right hab h').deriv_eq,hD.deriv,mul_one]
    exact P.kpos
  refine mix_increasing hab (bend_smooth.differentiable (by simp) z)
    hD.differentiableAt (bend_speed z) (by rw [hD.deriv,mul_one];exact P.kpos) ?_
  rw [bend_eq (by linarith)]
  nlinarith [P.ksmall]

end Plan

namespace Cut
variable {P : Plan E} (W : Cut P)

def a (z : ℝ) := P.A z - W.τ*bump z
def b (z : ℝ) := z + 2*W.τ*bump z

theorem a_smooth : ContDiff ℝ ∞ W.a := P.A_smooth.sub (contDiff_const.mul bump_smooth)
theorem b_smooth : ContDiff ℝ ∞ W.b := contDiff_id.add (contDiff_const.mul bump_smooth)

theorem a_start (h : z ≤ -9/10) : W.a z = -√(-z) := by
  rw [a,P.A_start h,bump_low (by linarith),mul_zero,sub_zero]
theorem b_start (h : z ≤ -2/3) : W.b z = z := by
  rw [b,bump_low h,mul_zero,add_zero]
theorem a_end (h : -1/8 ≤ z) : W.a z = P.k*z-W.τ := by
  rw [a,P.A_end h,bump_high (by linarith),mul_one]
theorem b_end (h : -1/3 ≤ z) : W.b z = z+2*W.τ := by
  rw [b,bump_high h,mul_one]

theorem a_speed (z : ℝ) : 0 < deriv W.a z := by
  rcases lt_or_ge z (-2/3) with h|h
  · have he : W.a =ᶠ[𝓝 z] P.A := by
      filter_upwards [ge_mem_nhds h] with t ht
      rw [a,bump_low ht,mul_zero,sub_zero]
    rw [he.deriv_eq]
    exact P.A_speed _
  rcases lt_or_ge (-1/3) z with h'|h'
  · have he : W.a =ᶠ[𝓝 z] fun t => P.A t-W.τ := by
      filter_upwards [le_mem_nhds h'] with t ht
      rw [a,bump_high ht,mul_one]
    rw [he.deriv_eq,deriv_sub_const]
    exact P.A_speed _
  have hd := ((P.A_smooth.differentiable (by simp) z).hasDerivAt.sub
    ((bump_smooth.differentiable (by simp) z).hasDerivAt.const_mul W.τ)).deriv
  rw [show deriv W.a z = _ from hd,P.A_mid (by linarith) (by linarith)]
  have hb : deriv bump z ≤ 3*P.L := by
    rw [bump,ramp_speed,show (1:ℝ)/(-1/3- -2/3) = 3 by norm_num,mul_comm]
    exact mul_le_mul_of_nonneg_left (P.ds _) (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hb W.τpos.le
  nlinarith [mul_le_mul_of_nonneg_right W.τle (show 0 ≤ P.L by linarith [P.large]),P.kL]

theorem b_speed (z : ℝ) : 0 < deriv W.b z := by
  have hd := ((hasDerivAt_id' z).add
    ((bump_smooth.differentiable (by simp) z).hasDerivAt.const_mul (2*W.τ))).deriv
  rw [show deriv W.b z = _ from hd]
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg (by norm_num) W.τpos.le)
    (ramp_monotone (by norm_num : (-2:ℝ)/3 < -1/3)).deriv_nonneg)

theorem a_onto : Function.Surjective W.a := by
  intro y
  let x := -(|y|+1)^2
  let v := (|y|+W.τ)/P.k
  have hx : x ≤ -9/10 := by unfold x; nlinarith [abs_nonneg y]
  have hv : 0 ≤ v := div_nonneg (add_nonneg (abs_nonneg y) W.τpos.le) P.kpos.le
  have he : y ∈ Icc (W.a x) (W.a v) := by
    rw [W.a_start hx,W.a_end (by linarith)]
    unfold x v
    rw [neg_neg,Real.sqrt_sq (by positivity),mul_div_cancel₀ _ P.kpos.ne']
    exact ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc (show x ≤ v by linarith)
    W.a_smooth.continuous.continuousOn he
  exact ⟨u,hu⟩

theorem b_onto : Function.Surjective W.b := by
  intro y
  let x := -|y|-1
  let v := |y|
  have hx : x ≤ -2/3 := by unfold x; linarith [abs_nonneg y]
  have hv : 0 ≤ v := abs_nonneg _
  have he : y ∈ Icc (W.b x) (W.b v) := by
    rw [W.b_start hx,W.b_end (by linarith)]
    unfold x v
    exact ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y,W.τpos]⟩
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc (show x ≤ v by linarith)
    W.b_smooth.continuous.continuousOn he
  exact ⟨u,hu⟩

def N := Function.invFun W.a
def J := Function.invFun W.b

theorem N_smooth : ContDiff ℝ ∞ W.N := inverse_smooth W.a_smooth W.a_speed W.a_onto
theorem J_smooth : ContDiff ℝ ∞ W.J := inverse_smooth W.b_smooth W.b_speed W.b_onto
theorem N_moves (w : ℝ) : deriv W.N w ≠ 0 := inverse_moves W.a_smooth W.a_speed W.a_onto w
theorem J_moves (w : ℝ) : deriv W.J w ≠ 0 := inverse_moves W.b_smooth W.b_speed W.b_onto w

theorem a_strict : StrictMono W.a := strictMono_of_deriv_pos W.a_speed
theorem b_strict : StrictMono W.b := strictMono_of_deriv_pos W.b_speed
theorem a_N (w : ℝ) : W.a (W.N w) = w := Function.rightInverse_invFun W.a_onto w
theorem b_J (w : ℝ) : W.b (W.J w) = w := Function.rightInverse_invFun W.b_onto w

theorem N_le : W.N w ≤ z ↔ w ≤ W.a z := by rw [← W.a_strict.le_iff_le,W.a_N]
theorem J_le : W.J w ≤ z ↔ w ≤ W.b z := by rw [← W.b_strict.le_iff_le,W.b_J]
theorem le_N : z ≤ W.N w ↔ W.a z ≤ w := by rw [← W.a_strict.le_iff_le,W.a_N]
theorem le_J : z ≤ W.J w ↔ W.b z ≤ w := by rw [← W.b_strict.le_iff_le,W.b_J]

theorem a_lo : W.a (-1) = -1 := by rw [W.a_start (by norm_num)]; norm_num
theorem a_hi : W.a 0 = -W.τ := by rw [W.a_end (by norm_num)]; ring
theorem b_lo : W.b (-1) = -1 := W.b_start (by norm_num)
theorem b_hi : W.b 0 = 2*W.τ := by rw [W.b_end (by norm_num),zero_add]

theorem N_far (hw : w ≤ -19/20) : W.N w = -w^2 := by
  apply W.a_strict.injective
  rw [W.a_N,W.a_start (by nlinarith),neg_neg,Real.sqrt_sq_eq_abs,abs_of_neg (by linarith),neg_neg]
theorem J_far (hw : w ≤ -2/3) : W.J w = w :=
  W.b_strict.injective ((W.b_J w).trans (W.b_start hw).symm)

theorem N_near (hw : -W.τ-P.k/8 ≤ w) : W.N w = (w+W.τ)/P.k := by
  apply W.a_strict.injective
  rw [W.a_N,W.a_end ((le_div_iff₀ P.kpos).mpr (by linarith)),
    mul_div_cancel₀ _ P.kpos.ne',add_sub_cancel_right]

theorem J_near (hw : 2*W.τ-1/3 ≤ w) : W.J w = w-2*W.τ := by
  apply W.b_strict.injective
  rw [W.b_J,W.b_end (by linarith),sub_add_cancel]

theorem below_balance (z : ℝ) : 2*W.a z + W.b z = 2*P.A z + z := by unfold a b; ring

end Cut

end Missing
