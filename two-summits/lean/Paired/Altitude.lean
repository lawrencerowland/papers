import Paired.Cutoff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
/-! Reparameterise the cutoff by the height of a ramp. The inverse
of the flat transition itself is only differentiated in the interior. -/
noncomputable section
open Set Real Filter Topology
open scoped ContDiff
namespace Paired.Third
variable {x y u : ℝ}

def clip (x : ℝ) := max 0 (min 1 x)
theorem clip_in (x : ℝ) : clip x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
theorem clip_on (h : x ∈ Icc (0:ℝ) 1) : clip x = x := by
  rw [clip,min_eq_right h.2,max_eq_right h.1]

theorem preimage_step (x : ℝ) : ∃ y ∈ Icc (0:ℝ) 1, smoothTransition y = clip x :=
  intermediate_value_Icc zero_le_one smoothTransition.continuous.continuousOn
    (by simpa using clip_in x)

def U (x : ℝ) := (preimage_step x).choose
theorem U_in (x : ℝ) : U x ∈ Icc (0:ℝ) 1 := (preimage_step x).choose_spec.1
theorem U_eq (x : ℝ) : smoothTransition (U x) = clip x := (preimage_step x).choose_spec.2

theorem U_mono : Monotone U := by
  intro x y h
  by_contra! hl
  have hh := step_strict (U_in y) (U_in x) hl
  rw [U_eq,U_eq] at hh
  exact hh.not_ge (max_le_max le_rfl (min_le_min le_rfl h))

def φ (x : ℝ) := D (U x)

theorem φ_mono : Monotone φ := D_mono.comp U_mono

theorem U_at (hu : u ∈ Icc (0:ℝ) 1) : U (smoothTransition u) = u :=
  step_strict.injOn (U_in _) hu ((U_eq _).trans (clip_on
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩))

theorem φ_low (hx : x ≤ smoothTransition (1/25)) : φ x = 0 := by
  have hu := U_mono hx
  rw [U_at (by norm_num)] at hu
  exact D_zero hu

theorem φ_high (hx : smoothTransition (24/25) ≤ x) : φ x = 1 := by
  have hu := U_mono hx
  rw [U_at (by norm_num)] at hu
  exact D_one hu

theorem φ_zero (hx : x ≤ 0) : φ x = 0 := φ_low (hx.trans (smoothTransition.nonneg _))
theorem φ_one (hx : 1 ≤ x) : φ x = 1 := φ_high ((smoothTransition.le_one _).trans hx)

theorem φ_step (u : ℝ) : φ (smoothTransition u) = D u := by
  rcases le_total u 0 with h|h
  · rw [smoothTransition.zero_of_nonpos h,φ_zero le_rfl,D_zero (by linarith)]
  rcases le_total u 1 with hh|hh
  · rw [φ,U_at ⟨h,hh⟩]
  rw [smoothTransition.one_of_one_le hh,φ_one le_rfl,D_one (by linarith)]

theorem φ_smooth : ContDiff ℝ ∞ φ := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases le_or_gt x 0 with h|h
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [ge_mem_nhds
      (h.trans_lt (smoothTransition.pos_of_pos (by norm_num : (0:ℝ) < 1/25)))] with t ht
    exact φ_low ht
  rcases le_or_gt 1 x with h'|h'
  · apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [le_mem_nhds
      ((smoothTransition.lt_one_of_lt_one (by norm_num : (24:ℝ)/25 < 1)).trans_le h')] with t ht
    exact φ_high ht
  have he : smoothTransition (U x) = x := (U_eq x).trans (clip_on ⟨h.le,h'.le⟩)
  have hu : U x ∈ Ioo (0:ℝ) 1 := by
    constructor
    · exact lt_of_not_ge fun hh => h.ne ((smoothTransition.zero_of_nonpos hh).symm.trans he)
    exact lt_of_not_ge fun hh => h'.ne (he.symm.trans (smoothTransition.one_of_one_le hh))
  obtain ⟨b,hb,hd⟩ := step_deriv_pos hu
  have hf := hd.hasFDerivAt_equiv hb.ne'
  have hc : ContDiffAt ℝ ∞ smoothTransition (U x) := smoothTransition.contDiff.contDiffAt
  have hn : 1 ≤ (∞ : WithTop ℕ∞) := by simp
  have hh := hc.to_localInverse hf hn
  have hr := (hc.hasStrictFDerivAt' hf hn).eventually_right_inverse
  rw [← he]
  apply (D_smooth.contDiffAt.comp _ hh).congr_of_eventuallyEq
  filter_upwards [hr] with y hy
  rw [Function.comp_apply,← φ_step,show smoothTransition (hc.localInverse hf hn y) = y from hy]

def G (z : ℝ) := (1/10)*φ (z/360) + (2/5)*φ ((z-360)/350)

theorem G_smooth : ContDiff ℝ ∞ G := by
  have hh := φ_smooth
  unfold G
  fun_prop

theorem G_mono : Monotone G := by
  intro x y h
  exact add_le_add
    (mul_le_mul_of_nonneg_left (φ_mono (div_le_div_of_nonneg_right h (by norm_num))) (by norm_num))
    (mul_le_mul_of_nonneg_left (φ_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right h _) (by norm_num))) (by norm_num))

theorem G_low (hx : x ≤ 0) : G x = 0 := by
  rw [G,φ_zero (by linarith : x/360 ≤ 0),φ_zero (by linarith : (x-360)/350 ≤ 0)]
  ring
theorem G_high (hx : 710 ≤ x) : G x = 1/2 := by
  rw [G,φ_one (by linarith : 1 ≤ x/360),φ_one (by linarith : 1 ≤ (x-360)/350)]
  ring
theorem G_lower (u : ℝ) : G (360*smoothTransition u) = 1/10*D u := by
  rw [G,show 360*smoothTransition u/360 = smoothTransition u by ring,φ_step,
    φ_zero (by linarith [smoothTransition.le_one u] :
      (360*smoothTransition u-360)/350 ≤ 0)]
  ring
theorem G_upper (u : ℝ) : G (360+350*smoothTransition u) = 1/10+2/5*D u := by
  rw [G,show (360+350*smoothTransition u-360)/350 = smoothTransition u by ring,φ_step,
    φ_one (by linarith [smoothTransition.nonneg u] : 1 ≤ (360+350*smoothTransition u)/360)]
  ring
end Paired.Third
