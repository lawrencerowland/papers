import Detours.Design

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Water.Last Water.Wrap Water.Spiral
namespace Route

variable {f : Plane → ℝ} {n : ℕ} {c : ℝ}

theorem levels_down : Tendsto slack atTop (𝓝[>] (0:ℝ)) := by
  have ht : Tendsto edge atTop (𝓝 (0:ℝ)) := by
    have hh := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4))
    unfold edge within
    simp only [add_zero,one_div]
    exact hh
  have hu : Continuous (fun t : ℝ => 400 * smoothTransition (t/2)) := by fun_prop
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [Function.comp_apply,zero_div,smoothTransition.zero,mul_zero] using
      (hu.tendsto 0).comp ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact slack_pos hn

theorem floor_exp (hn : 0 < n) : exp (-8*n) ≤ slack n := by
  have ht := half_pos (positive hn)
  have he : expNegInvGlue (edge n/2) = exp (-8*n) := by
    rw [expNegInvGlue,if_neg ht.not_ge,edge,within,add_zero]
    congr 1
    rw [inv_div,one_div,div_inv_eq_mul];ring
  rw [← he,slack,smoothTransition,← mul_div_assoc,le_div_iff₀ (smoothTransition.pos_denom _),
    mul_comm 400]
  exact mul_le_mul_of_nonneg_left
    (by linarith [glue_le_one (edge n/2),glue_le_one (1-edge n/2)]) (expNegInvGlue.nonneg _)

theorem basic (hf : Admissible f) {δ : ℝ} (hd : 0 < δ) : 4 ≤ L f δ := by
  have h := (attained hf hd).1.some.cost
  norm_num [span,P,Q] at h
  exact h

theorem no_faster (hf : Admissible f) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, L f (slack n) ≤ exp (c*n) := by
  have hp := show 0 < c/8 by positivity
  have hh := (subpower hf _ hp).comp levels_down
  filter_upwards [hh.eventually (eventually_lt_nhds zero_lt_one),eventually_gt_atTop 0]
    with n he hn
  have hl : exp (-(c*n)) ≤ (slack n)^(c/8) := by
    rw [show -(c*n) = -8*(n:ℝ)*(c/8) by ring,Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le (floor_exp hn) hp.le
  have ht := (mul_le_mul_of_nonneg_right hl (show 0 ≤ L f (slack n) by
    linarith [basic hf (slack_pos hn)])).trans he.le
  rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _),one_mul] at ht
  exact ht

theorem monotone_length (hf : Admissible f) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    L f y ≤ L f x :=
  (attained hf (hx.trans_le h)).2 _ (Water.Detour.lower (attained hf hx).1 (sub_le_sub_left h _))

def sample (f : Plane → ℝ) (n : ℕ) : ℕ := ⌈L f (slack (max 33 n))⌉₊

theorem ordered (hf : Admissible f) : Monotone (sample f) := by
  intro m n h
  exact Nat.ceil_mono (monotone_length hf (slack_pos (by omega : 0 < max 33 n))
    (slack_anti (by omega) (max_le_max le_rfl h)))

theorem slow_sample (hf : Admissible f) : slowCount (sample f) := by
  intro c hc
  have hp : 0 < c/2 := by positivity
  have ht : Tendsto (fun n : ℕ => exp (c/2*n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hp)
  filter_upwards [eventually_ge_atTop 33,no_faster hf hp,
    ht.eventually (eventually_ge_atTop 2)] with n hn he hu
  have hh := basic hf (slack_pos (by omega : 0 < n))
  rw [sample,max_eq_right hn]
  apply (Nat.ceil_lt_add_one (show 0 ≤ L f (slack n) by linarith)).le.trans
  rw [show c*n = c/2*n+c/2*n by ring,Real.exp_add]
  nlinarith

/-- One fixed survey realises the sampled length of every admissible hill
up to universal multiplicative constants, even when the original survey and
pass height are completely different. -/
theorem universal (hf : Admissible f) :
    ∃ g : Plane → ℝ, Admissible g ∧ bestPass g = 400 ∧ Last.same g (Last.hill 0) ∧
      ∀ n ≥ 33, L g (slack n) ∈ Icc (L f (slack n) / 8) (74 * L f (slack n)) := by
  obtain ⟨g,hg,hs,hr,_,he⟩ := design (sample f) (ordered hf) (slow_sample hf)
  refine ⟨g,hg,hs,hr,?_⟩
  intro n hn
  have ht := he n hn
  rw [sample,max_eq_right hn] at ht
  have hh := basic hf (slack_pos (by omega : 0 < n))
  have hu := Nat.ceil_lt_add_one (show 0 ≤ L f (slack n) by linarith)
  exact ⟨(div_le_div_of_nonneg_right (Nat.le_ceil _) (by norm_num)).trans ht.1,
    ht.2.trans (by linarith)⟩

end Route
end Waves
end Detours
