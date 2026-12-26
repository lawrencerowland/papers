import Detours.Transfer

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

variable {d B C η a δ : ℝ} {f : Plane → ℝ}

theorem fit (hC : 0 < C) (ha : 0 < a) (hη : 0 < η) (d : ℝ) :
    ∃ n : ℕ, d ≤ scale C a (η/4^n) := by
  have he := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).const_div_atTop η
  have ht : Tendsto (fun n : ℕ => d * (η/4^n)^a) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.zero_rpow ha.ne',mul_zero] using
      (((Real.continuous_rpow_const ha.le).continuousAt.tendsto.comp he).const_mul d)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hC)).exists
  exact ⟨n,(le_div_iff₀ (by positivity)).mpr hn.le⟩

/-- The bound is uniform even over the starting budgets and distances.
    Halving the desired error does not require any bound on the first walk. -/
theorem compress (hf : ContDiff ℝ ∞ f) (ha : 0 < a) (ha' : a ≤ 1/2) :
    ∃ C > 0, ∀ η, 0 < η → η ≤ 1 → ∀ d B, Can f P Q d B →
      ∃ r, r ≤ scale C a η ∧ Can f P Q r (B + 6*η*scale C a η) := by
  obtain ⟨C,hC,h⟩ := exchange hf ha (by linarith)
  refine ⟨C,hC,?_⟩
  intro η hη hη' d B hd
  obtain ⟨n,hn⟩ := fit hC ha hη d
  exact shrink h hC ha' hd n hη hη' hn

theorem small_cost (C : ℝ) (ha : a < 1/2) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 6*δ^2*scale C a (δ^2) ≤ δ/2 := by
  have hv : Tendsto (fun δ : ℝ => 6*C*δ^(1-2*a)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (vanish (show 0 < 1-2*a by linarith)).const_mul (6*C)
  filter_upwards [self_mem_nhdsWithin,hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with δ hδ hh
  change 0 < δ at hδ
  change 6*C*δ^(1-2*a) < 1/2 at hh
  have he : (δ^2)^a = δ^(2*a) := by
    simpa using (Real.rpow_natCast_mul hδ.le 2 a).symm
  rw [scale,he]
  rw [Real.rpow_sub hδ,Real.rpow_one] at hh
  exact le_trans (le_of_eq (by ring : 6*δ^2*(C/δ^(2*a)) =
    δ*(6*C*(δ/δ^(2*a))))) ((mul_le_mul_of_nonneg_left hh.le hδ.le).trans_eq (by ring))

/-- A route with arbitrarily many dips can be shortened, spending at most
    half of the prescribed tolerance, on any fixed smooth height map. -/
theorem shorten (hf : ContDiff ℝ ∞ f) (ha : 0 < a) (ha' : a < 1/2) :
    ∃ C > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ d B, Can f P Q d B →
      ∃ r, r ≤ C / δ^(2*a) ∧ Can f P Q r (B + δ/2) := by
  obtain ⟨C,hC,h⟩ := compress hf ha ha'.le
  refine ⟨C,hC,?_⟩
  filter_upwards [small_cost C ha',Ioo_mem_nhdsGT zero_lt_one] with δ he hδ
  intro d B hd
  obtain ⟨r,hr,hu⟩ := h (δ^2) (pow_pos hδ.1 _) (pow_le_one₀ hδ.1.le hδ.2.le) d B hd
  have heq : (δ^2)^a = δ^(2*a) := by
    simpa using (Real.rpow_natCast_mul hδ.1.le 2 a).symm
  rw [scale,heq] at hr
  exact ⟨r,hr,hu.bigger (by linarith)⟩

end Descent
end Detours
