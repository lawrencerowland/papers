import Paired.Gaps
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Three properties of the transition used in the paper. It has positive
speed between endpoints. Every derivative is bounded on the line. Scaling
a rise multiplies the k-th derivative by the k-th power of the reciprocal length. -/
noncomputable section
open Filter Topology Real Set
open scoped ContDiff
namespace Paired

theorem glue_deriv (u : ℝ) :
    HasDerivAt expNegInvGlue ((u⁻¹)^2 * expNegInvGlue u) u := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u

theorem step_speed {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    0 < deriv smoothTransition u := by
  have h0 := hu.1
  have h1 := sub_pos.mpr hu.2
  have hv := (glue_deriv (1-u)).comp u ((hasDerivAt_id' u).const_sub 1)
  have hh := (glue_deriv u).div ((glue_deriv u).add hv) (smoothTransition.pos_denom u).ne'
  change 0 < deriv (expNegInvGlue / (expNegInvGlue + (expNegInvGlue ∘ (fun y : ℝ => 1-y)))) u
  rw [hh.deriv]
  simp only [Pi.add_apply,Function.comp_apply,mul_neg_one]
  have ha := expNegInvGlue.pos_of_pos h0
  have hb := expNegInvGlue.pos_of_pos h1
  apply div_pos _ (by positivity)
  have hv' : 0 < (u⁻¹^2+(1-u)⁻¹^2) * expNegInvGlue u * expNegInvGlue (1-u) := by positivity
  linarith

theorem step_deriv_pos {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ b : ℝ, 0 < b ∧ HasDerivAt smoothTransition b u :=
  ⟨_,step_speed hu,((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).differentiable
    (by simp) u).hasDerivAt⟩

theorem step_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedDeriv k smoothTransition t‖ ≤ C := by
  have hh : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hh.continuous_iteratedDeriv k (by exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top))).continuousOn
  refine ⟨max 0 (max B (‖iteratedDeriv k (fun _ : ℝ => (0:ℝ)) 0‖ +
    ‖iteratedDeriv k (fun _ : ℝ => (1:ℝ)) 0‖)),le_max_left ..,?_⟩
  intro t
  apply le_trans _ (le_max_right _ _)
  have he (r : ℝ) :
      iteratedDeriv k (fun _ : ℝ => r) t = iteratedDeriv k (fun _ : ℝ => r) 0 :=
    by simpa only [zero_add] using (congrFun (iteratedDeriv_comp_add_const k
      (fun _ : ℝ => r) t) 0).symm
  by_cases h : t < 0
  · have he' : smoothTransition =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds h] with u hu using smoothTransition.zero_of_nonpos hu.le
    rw [he'.iteratedDeriv_eq k,he]
    exact le_max_of_le_right (le_add_of_nonneg_right (norm_nonneg _))
  by_cases h' : 1 < t
  · have he' : smoothTransition =ᶠ[𝓝 t] (fun _ => (1:ℝ)) := by
      filter_upwards [lt_mem_nhds h'] with u hu using smoothTransition.one_of_one_le hu.le
    rw [he'.iteratedDeriv_eq k,he]
    exact le_max_of_le_right (le_add_of_nonneg_left (norm_nonneg _))
  exact le_max_of_le_left (hB t ⟨le_of_not_gt h,le_of_not_gt h'⟩)

def rise (a b d x : ℝ) := d * smoothTransition (b⁻¹ * (x + -a))

@[fun_prop] theorem rise_smooth (a b d : ℝ) : ContDiff ℝ ∞ (rise a b d) := by
  have ht : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold rise
  fun_prop

theorem rise_scale (a b d x : ℝ) (k : ℕ) :
    iteratedDeriv k (rise a b d) x =
      d * (b⁻¹^k * iteratedDeriv k smoothTransition (b⁻¹*(x + -a))) := by
  have ht : ContDiff ℝ k smoothTransition := smoothTransition.contDiff
  have hh : ContDiff ℝ k (fun t : ℝ => smoothTransition (b⁻¹*(t + -a))) := by fun_prop
  unfold rise
  rw [iteratedDeriv_const_mul hh.contDiffAt,iteratedDeriv_comp_add_const k
    (fun v => smoothTransition (b⁻¹*v)),iteratedDeriv_comp_const_mul ht]

theorem rise_positive {a b d x : ℝ} (hb : 0 < b) (hd : 0 < d) (hx : x ∈ Ioo a (a+b)) :
    0 < deriv (rise a b d) x := by
  have hu : b⁻¹*(x + -a) ∈ Ioo (0:ℝ) 1 := by
    rw [mem_Ioo,inv_mul_lt_iff₀ hb]
    exact ⟨mul_pos (inv_pos.mpr hb) (by linarith [hx.1]),by linarith [hx.2]⟩
  have he := rise_scale a b d x 1
  rw [iteratedDeriv_one,iteratedDeriv_one,pow_one] at he
  rw [he]
  exact mul_pos hd (mul_pos (inv_pos.mpr hb) (step_speed hu))

end Paired
