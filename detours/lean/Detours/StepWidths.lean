import Detours.ReadingTimes

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

local notation "S" => Real.smoothTransition

theorem constant_size (c : ℝ) (hc : ‖c‖ ≤ 1) (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (fun _ : ℝ => c) x‖ ≤ 1 := by
  cases n with
  | zero => simpa using hc
  | succ n =>
    rw [iteratedDeriv_succ']
    have eq : deriv (fun _ : ℝ => c) = fun _ => 0 := by ext t; simp
    rw [eq]
    suffices h : iteratedDeriv n (fun _ : ℝ => (0:ℝ)) = 0 by simp [h]
    clear x
    induction n with
    | zero => simp; rfl
    | succ n ih => rw [iteratedDeriv_succ,ih];ext; simp

theorem step_size (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ t, ‖iteratedDeriv n S t‖ ≤ C := by
  have h : Continuous (fun t => ‖iteratedDeriv n S t‖) :=
    (show ContDiff ℝ ∞ S from smoothTransition.contDiff).continuous_iteratedDeriv n
      (mod_cast le_top) |>.norm
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).bddAbove_image h.continuousOn
  refine ⟨max 1 C,le_max_left _ _,fun t => ?_⟩
  rcases lt_or_ge t 0 with ht|ht
  · have he : S =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      exact smoothTransition.zero_of_nonpos hs.le
    rw [he.iteratedDeriv_eq n]
    exact (constant_size 0 (by simp) n t).trans (le_max_left _ _)
  rcases lt_or_ge 1 t with hu|hu
  · have he : S =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [eventually_gt_nhds hu] with s hs
      exact smoothTransition.one_of_one_le hs.le
    rw [he.iteratedDeriv_eq n]
    exact (constant_size 1 (by simp) n t).trans (le_max_left _ _)
  exact (hC ⟨t,⟨ht,hu⟩,rfl⟩).trans (le_max_right _ _)

theorem ramp_size {C : ℝ} {n : ℕ} (h : ∀ t, ‖iteratedDeriv n S t‖ ≤ C)
    (a b t : ℝ) (hab : a < b) :
    ‖iteratedDeriv n (Paired.ramp a b) t‖ ≤ (b-a)⁻¹^n*C := by
  have he : Paired.ramp a b = fun x => (fun y => S ((b-a)⁻¹*y)) (x + -a) := by
    ext x
    simp only [Paired.ramp,sub_eq_add_neg,div_eq_inv_mul]
  rw [he,iteratedDeriv_comp_add_const n (fun y => S ((b-a)⁻¹*y)) (-a),
    iteratedDeriv_comp_const_mul (show ContDiff ℝ n S from smoothTransition.contDiff),
    norm_mul,norm_pow,Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hab.le))]
  exact mul_le_mul_of_nonneg_left (h _) (by have := sub_pos.mpr hab;positivity)

variable {x : ℕ → ℝ}

theorem split_step (hx : Levels x) (n : ℕ) :
    part x n = Paired.ramp (x n) (x (n+1)) - Paired.ramp 400 401 := by
  ext t
  simp only [part,Pi.sub_apply]
  have he : Paired.ramp 400 401 t = S (t-400) := by norm_num [Paired.ramp]
  rw [he]
  rcases le_total t 400 with ht|ht
  · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht),sub_zero,sub_zero,mul_one]
  rw [Paired.after (hx.next _) ((hx.low _).le.trans ht),one_mul]

theorem part_size (hx : Levels x) (i : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ n t,
    ‖iteratedFDeriv ℝ i (part x n) t‖ ≤ ((x (n+1)-x n)⁻¹^i + 1)*C := by
  obtain ⟨C,hC,h⟩ := step_size i
  refine ⟨C,hC,fun n t => ?_⟩
  have hr (a b : ℝ) : ContDiff ℝ i (Paired.ramp a b) := by unfold Paired.ramp; fun_prop
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,split_step hx n,
    iteratedDeriv_sub (hr _ _).contDiffAt (hr _ _).contDiffAt,add_mul]
  apply (norm_sub_le _ _).trans
  refine add_le_add (ramp_size h _ _ t (hx.next n)) ?_
  simpa [show (401:ℝ)-400 = 1 by norm_num] using ramp_size h 400 401 t (by norm_num)

end Collection
end Detours
