import Distribution.Densities

/-! Measurable readings, including discontinuous bin indicators, are
admitted. One transformation must match the entire list simultaneously. -/
open Set Metric Filter Topology MeasureTheory
noncomputable section
namespace Distribution

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem average_linear {φ : α → ℝ} (hm : Measurable φ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) :
    ∃ L : (α →₁[μ] ℝ) →L[ℝ] ℝ, ∀ q, L q = ∫ x, φ x * q x ∂μ := by
  have hi (q : α →₁[μ] ℝ) : Integrable (fun x => φ x * q x) μ :=
    (L1.integrable_coeFn q).bdd_mul hm.aestronglyMeasurable ⟨B,hb⟩
  let L : (α →₁[μ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q => ∫ x, φ x * q x ∂μ
      map_add' := by
        intro p q
        rw [← integral_add (hi p) (hi q)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add p q] with x hx
        rw [hx,Pi.add_apply,mul_add]
      map_smul' := by
        intro a q
        change _ = a • (∫ x, φ x * q x ∂μ)
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul a q] with x hx
        rw [hx,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm] }
  have bd (q : α →₁[μ] ℝ) : ‖L q‖ ≤ B * ‖q‖ := by
    rw [L1.norm_eq_integral_norm,← integral_const_mul]
    apply norm_integral_le_of_norm_le ((L1.integrable_coeFn q).norm.const_mul B)
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  exact ⟨L.mkContinuous B bd,fun _ => rfl⟩

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    [ContinuousAdd U] [ContinuousSMul ℝ U]
    {C : Set U} {j : U →L[ℝ] (α →₁[μ] ℝ)} {p q : α →₁[μ] ℝ}

/-- The observable form, under continuous transport on a dense convex
family. Positivity of the source is unnecessary for this direction. -/
theorem finite_averages {ι : Type*} (g : ι → (α →₁[μ] ℝ) → (α →₁[μ] ℝ))
    (hp : p ∈ densities μ) (hq : q ∈ densities μ) (hpos : ∀ᵐ x ∂μ, 0 < q x)
    (hC : Convex ℝ C) (dense : densities μ ⊆ closure (j '' C))
    (himg : ∀ i, g i p ∈ densities μ)
    (hmove : ∀ a ∈ C, ∃ V : U → ι,
      ContinuousOn (fun c => g (V c) p) C ∧
      ∀ c ∈ C, g (V c) (j a) = j c ∧ dist (g (V c) p) (g (V c) (j a)) ≤ dist p (j a))
    (d : ℕ) (φ : Fin d → α → ℝ) (hmeas : ∀ k, Measurable (φ k))
    (hbd : ∀ k, ∃ B : ℝ, ∀ x, ‖φ k x‖ ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ i, dist (g i p) q < ε ∧
      ∀ k, (∫ x, φ k x * g i p x ∂μ) = ∫ x, φ k x * q x ∂μ := by
  choose B hB using hbd
  choose L hL using fun k => average_linear (μ := μ) (hmeas k) (hB k)
  let A := ContinuousLinearMap.pi L
  have sub : range (fun i => g i p) ⊆ densities μ := by
    rintro _ ⟨i,rfl⟩
    exact himg i
  have hi := mixtures_interior (densities_convex μ) hq (positive_mixtures hq hpos) A
  have hx := finite_exact (densities_convex μ) hq ⟨2,fun _ h => densities_diameter h hq⟩
    hC dense sub (of_transport g (dense hp) hmove) hi
  obtain ⟨_,⟨⟨i,rfl⟩,he⟩,hd⟩ := Metric.mem_closure_iff.mp hx ε hε
  refine ⟨i,by rwa [dist_comm],fun k => ?_⟩
  rw [← hL,← hL]
  exact congrFun he k

end Distribution
