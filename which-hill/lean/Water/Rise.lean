import Water.Ramp

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

namespace Board
variable (B : Board) {v w z : ℂ} {x y : ℝ}

/-! A smooth profile with the exact quadratic shape in the crossing tile.
The derivative is nonzero except at the two tops, the pass and the rim. -/

def arm (d t : ℝ) := 800 - (800-B.shelfBase t)*curtain d t

def R (y : ℝ) :=
  (800 - (800-B.shelfBase (y-B.b))*curtain (1+B.b) (B.b-y)*curtain (1-B.b) (y-B.b)) *
    smoothTransition (y+2) * smoothTransition (2-y)

@[fun_prop] theorem R_smooth : ContDiff ℝ ∞ B.R := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold R;fun_prop

theorem long : 1/20 < 1+B.b := by linarith [B.b_eq]
theorem short : 1/20 < 1-B.b := by linarith [B.b_eq]

theorem R_before (h : y ≤ -1) : B.R y = 800 * smoothTransition (y+2) := by
  rw [R,curtain_outside B.long (by linarith : 1+B.b ≤ B.b-y),
    smoothTransition.one_of_one_le (show 1 ≤ 2-y by linarith)]
  ring

theorem R_after (h : 1 ≤ y) : B.R y = 800 * smoothTransition (2-y) := by
  rw [R,curtain_outside B.short (by linarith : 1-B.b ≤ y-B.b),
    smoothTransition.one_of_one_le (show 1 ≤ y+2 by linarith)]
  ring

theorem R_inner (h : |y-B.b| ≤ 1/20) : B.R y = B.shelfBase (y-B.b) := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  rw [R,curtain_inside B.long (by linarith : B.b-y ≤ 1/20),curtain_inside B.short hr,
    smoothTransition.one_of_one_le (show 1 ≤ y+2 by linarith [B.long]),
    smoothTransition.one_of_one_le (show 1 ≤ 2-y by linarith [B.short])]
  ring

theorem R_core (h : |y-B.b| ≤ B.η) : B.R y = 200 + (y-B.b)^2 := by
  rw [B.R_inner (h.trans (by linarith [B.cap])),B.shelf_low h]

theorem R_left (h : y ∈ Icc (-1:ℝ) B.b) : B.R y = B.arm (1+B.b) (B.b-y) := by
  rw [R,curtain_inside B.short (by linarith [h.2,B.pos] : y-B.b ≤ 1/20),
    smoothTransition.one_of_one_le (show 1 ≤ y+2 by linarith [h.1]),
    smoothTransition.one_of_one_le (show 1 ≤ 2-y by linarith [h.2,B.b_range.2]),arm,
    show B.b-y = -(y-B.b) by ring,B.shelf_even]
  rw [neg_sub];ring

theorem R_right (h : y ∈ Icc B.b 1) : B.R y = B.arm (1-B.b) (y-B.b) := by
  rw [R,curtain_inside B.long (by linarith [h.1,B.pos] : B.b-y ≤ 1/20),
    smoothTransition.one_of_one_le (show 1 ≤ y+2 by linarith [h.1,B.b_range.1]),
    smoothTransition.one_of_one_le (show 1 ≤ 2-y by linarith [h.2]),arm]
  ring

@[simp] theorem R_b : B.R B.b = 200 := by
  rw [B.R_core (by simp;linarith [B.pos] : |B.b-B.b| ≤ B.η)]
  ring

@[simp] theorem R_minus : B.R (-1) = 800 := by norm_num [B.R_before le_rfl]
@[simp] theorem R_plus : B.R 1 = 800 := by norm_num [B.R_after le_rfl]
@[simp] theorem R_first : B.R (-2) = 0 := by norm_num [B.R_before (by norm_num : (-2:ℝ) ≤ -1)]
@[simp] theorem R_last : B.R 2 = 0 := by norm_num [B.R_after (by norm_num : (1:ℝ) ≤ 2)]

theorem arm_speed {d t : ℝ} (hd : 1/20 < d) (hs : d ≤ 2) (h : t ∈ Ioo 0 d) :
    ∃ c, 0 < c ∧ HasDerivAt (B.arm d) c t := by
  have hq := sub_pos.mpr hd
  have hr := smoothTransition.pos_of_pos (div_pos (sub_pos.mpr h.2) hq)
  have he : 0 < 800-B.shelfBase t := by
    linarith [B.shelf_upper (show |t| ≤ 2 by rw [abs_of_pos h.1];linarith [h.2])]
  let u := fun q : ℝ => (d-q)/(d-1/20)
  have hu : HasDerivAt u (-1/(d-1/20)) t :=
    ((hasDerivAt_id' t).const_sub d).div_const _
  have ht : HasDerivAt smoothTransition (deriv smoothTransition (u t)) (u t) :=
    ((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).differentiable
      (by simp) _).hasDerivAt
  have hp : 0 ≤ deriv smoothTransition (u t) := smoothTransition.monotone.deriv_nonneg
  obtain ⟨a,ha,hd'⟩ := B.shelf_speed h.1
  have hn := (hd'.const_sub 800).mul (ht.comp t hu)
  refine ⟨_,?_,hn.const_sub 800⟩
  have hx : deriv smoothTransition (u t) * (-1/(d-1/20)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hp
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hq.le)
  exact neg_pos.mpr (add_neg_of_neg_of_nonpos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hr) (mul_nonpos_of_nonneg_of_nonpos he.le hx))

theorem R_first_speed (h : y ∈ Ioo (-2:ℝ) (-1)) : 0 < deriv B.R y := by
  obtain ⟨c,hc,he⟩ := step_deriv_pos (show y+2 ∈ Ioo (0:ℝ) 1 by
    constructor <;> linarith [h.1,h.2])
  have hd := (he.comp y ((hasDerivAt_id' y).add_const 2)).const_mul 800
  have hr : B.R =ᶠ[𝓝 y] fun t => 800*smoothTransition (t+2) := by
    filter_upwards [gt_mem_nhds h.2] with t ht using B.R_before ht.le
  rw [(hd.congr_of_eventuallyEq hr).deriv]
  linarith

theorem R_last_speed (h : y ∈ Ioo (1:ℝ) 2) : deriv B.R y < 0 := by
  obtain ⟨c,hc,he⟩ := step_deriv_pos (show 2-y ∈ Ioo (0:ℝ) 1 by
    constructor <;> linarith [h.1,h.2])
  have hd := (he.comp y ((hasDerivAt_id' y).const_sub 2)).const_mul 800
  have hr : B.R =ᶠ[𝓝 y] fun t => 800*smoothTransition (2-t) := by
    filter_upwards [lt_mem_nhds h.1] with t ht using B.R_after ht.le
  rw [(hd.congr_of_eventuallyEq hr).deriv]
  linarith

theorem R_left_speed (h : y ∈ Ioo (-1:ℝ) B.b) : deriv B.R y < 0 := by
  obtain ⟨c,hc,he⟩ := B.arm_speed B.long (by linarith [B.b_range.2])
    (show B.b-y ∈ Ioo 0 (1+B.b) by constructor <;> linarith [h.1,h.2])
  have hd := he.comp y ((hasDerivAt_id' y).const_sub B.b)
  have hr : B.R =ᶠ[𝓝 y] fun t => B.arm (1+B.b) (B.b-t) := by
    filter_upwards [Icc_mem_nhds h.1 h.2] with t ht using B.R_left ht
  rw [(hd.congr_of_eventuallyEq hr).deriv]
  linarith

theorem R_right_speed (h : y ∈ Ioo B.b 1) : 0 < deriv B.R y := by
  obtain ⟨c,hc,he⟩ := B.arm_speed B.short (by linarith [B.b_eq])
    (show y-B.b ∈ Ioo 0 (1-B.b) by
      constructor
      · exact sub_pos.mpr h.1
      · linarith [h.2])
  have hd := he.comp y ((hasDerivAt_id' y).sub_const B.b)
  have hr : B.R =ᶠ[𝓝 y] fun t => B.arm (1-B.b) (t-B.b) := by
    filter_upwards [Icc_mem_nhds h.1 h.2] with t ht using B.R_right ht
  rw [(hd.congr_of_eventuallyEq hr).deriv]
  linarith

theorem R_crit (h : y ∈ Ioo (-2:ℝ) 2) (he : deriv B.R y = 0) :
    y = -1 ∨ y = 1 ∨ y = B.b := by
  rcases lt_trichotomy y (-1) with ha|ha|ha
  · exact ((B.R_first_speed ⟨h.1,ha⟩).ne he.symm).elim
  · exact Or.inl ha
  rcases lt_trichotomy y B.b with hb|hb|hb
  · exact ((B.R_left_speed ⟨ha,hb⟩).ne he).elim
  · exact Or.inr (Or.inr hb)
  rcases lt_trichotomy y 1 with hc|hc|hc
  · exact ((B.R_right_speed ⟨hb,hc⟩).ne he.symm).elim
  · exact Or.inr (Or.inl hc)
  exact ((B.R_last_speed ⟨hc,h.2⟩).ne he).elim

theorem down : StrictAntiOn B.R (Icc (-1) B.b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) B.R_smooth.continuous.continuousOn
  rw [interior_Icc];exact fun _ h => B.R_left_speed h

theorem up_to_top : StrictMonoOn B.R (Icc B.b 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) B.R_smooth.continuous.continuousOn
  rw [interior_Icc];exact fun _ h => B.R_right_speed h

theorem shelf (h : y ∈ Icc (-3/2:ℝ) (3/2)) : 200 ≤ B.R y := by
  have hh : smoothTransition (1/2) = 1/2 := by
    have hq := step_flip (1/2)
    rw [show (1:ℝ)-1/2=1/2 by norm_num] at hq;linarith
  rcases le_total y (-1) with ha|ha
  · rw [B.R_before ha]
    linarith [smoothTransition.monotone (show 1/2 ≤ y+2 by linarith [h.1])]
  rcases le_total 1 y with hb|hb
  · rw [B.R_after hb]
    linarith [smoothTransition.monotone (show 1/2 ≤ 2-y by linarith [h.2])]
  rw [← B.R_b]
  rcases le_total y B.b with he|he
  · exact B.down.antitoneOn ⟨ha,he⟩ ⟨ha.trans he,le_rfl⟩ he
  exact B.up_to_top.monotoneOn ⟨le_rfl,B.b_range.2.le⟩ ⟨he,hb⟩ he

theorem high (h : y ∈ Icc (19/20:ℝ) 1) : 500 ≤ B.R y := by
  have hh := step_flip (1/2)
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at hh
  rw [B.R_right ⟨by linarith [B.b_eq,h.1],h.2⟩,arm]
  have hc : curtain (1-B.b) (y-B.b) ≤ 1/2 := by
    unfold curtain
    apply (smoothTransition.monotone (show (1-B.b-(y-B.b))/(1-B.b-1/20) ≤ 1/2 by
      rw [div_le_iff₀ (by linarith [B.b_eq])];linarith [h.1,B.b_eq])).trans
    linarith
  have hn : 0 ≤ curtain (1-B.b) (y-B.b) := smoothTransition.nonneg _
  linarith [mul_le_mul_of_nonneg_right
    (show 800-B.shelfBase (y-B.b) ≤ 600 by linarith [B.shelf_lower (y-B.b)]) hn]

theorem R_pos (h : y ∈ Ioo (-2:ℝ) 2) : 0 < B.R y := by
  rcases le_total y (-1) with ha|ha
  · rw [B.R_before ha]
    exact mul_pos (by norm_num) (smoothTransition.pos_of_pos (by linarith [h.1]))
  rcases le_total 1 y with hb|hb
  · rw [B.R_after hb]
    exact mul_pos (by norm_num) (smoothTransition.pos_of_pos (by linarith [h.2]))
  linarith [B.shelf (show y ∈ Icc (-3/2:ℝ) (3/2) by constructor <;> linarith)]

end Board
end Water.Trade
