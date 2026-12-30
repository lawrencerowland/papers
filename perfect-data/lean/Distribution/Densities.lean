import Distribution.Interior
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Metric Filter Topology MeasureTheory
noncomputable section
namespace Distribution

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Densities of probability measures, for an arbitrary base measure. -/
def densities (μ : Measure α) : Set (α →₁[μ] ℝ) :=
  {q | (∀ᵐ x ∂μ, 0 ≤ q x) ∧ L1.integralCLM q = 1}

variable {p q : α →₁[μ] ℝ}

theorem densities_convex (μ : Measure α) : Convex ℝ (densities μ) := by
  intro u hu v hv a b ha hb hab
  constructor
  · filter_upwards [hu.1,hv.1,Lp.coeFn_add (a • u) (b • v),Lp.coeFn_smul a u,
      Lp.coeFn_smul b v] with x hx hy h h1 h2
    rw [h,Pi.add_apply,h1,h2,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  · rw [map_add,map_smul,map_smul,hu.2,hv.2,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
    exact hab

private theorem mass (u : α →₁[μ] ℝ) (hu : ∀ᵐ x ∂μ, 0 ≤ u x) :
    L1.integralCLM u = ‖u‖ := by
  rw [← L1.integral_eq]
  rw [L1.integral_eq_integral,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  exact (Real.norm_of_nonneg hx).symm

theorem densities_diameter (hp : p ∈ densities μ) (hq : q ∈ densities μ) :
    dist p q ≤ 2 := by
  rw [dist_eq_norm]
  apply (norm_sub_le p q).trans
  rw [← mass _ hp.1,← mass _ hq.1,hp.2,hq.2]
  norm_num

private def tail (p q : α →₁[μ] ℝ) (n : ℕ) :=
  Lp.posPart (p - (n:ℝ) • q)

private theorem tail_eval (p q : α →₁[μ] ℝ) (n : ℕ) :
    ∀ᵐ x ∂μ, tail p q n x = max (p x - (n:ℝ)*q x) 0 := by
  filter_upwards [Lp.coeFn_posPart (p - (n:ℝ) • q),Lp.coeFn_sub p ((n:ℝ) • q),
    Lp.coeFn_smul (n:ℝ) q] with x h h1 h2
  unfold tail
  rw [h,h1,Pi.sub_apply,h2,Pi.smul_apply,smul_eq_mul]

private theorem tail_small (hp : p ∈ densities μ) (hq : ∀ᵐ x ∂μ, 0 < q x) :
    Tendsto (fun n => ‖tail p q n‖) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => ∫ x, max (p x - (n:ℝ)*q x) 0 ∂μ) atTop
      (𝓝 (∫ _x : α, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => p x)
    · intro n
      exact ((Lp.aestronglyMeasurable p).sub
        ((Lp.aestronglyMeasurable q).const_mul (n:ℝ))).sup aestronglyMeasurable_const
    · exact L1.integrable_coeFn _
    · intro n
      filter_upwards [hp.1,hq] with x hx hy
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (by positivity)) hx
    · filter_upwards [hq] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (p x/q x))] with n hn
      exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hx).mp hn))).symm
  rw [integral_zero] at hi
  apply hi.congr'
  filter_upwards with n
  have hn := tail_eval p q n
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [hx,Real.norm_of_nonneg (le_max_right _ _)]

private theorem reverse_mix (hp : p ∈ densities μ) (hq : q ∈ densities μ)
    (D : ℝ) (hD : 1 < D) (h : ∀ᵐ x ∂μ, p x ≤ D * q x) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∃ z ∈ densities μ, q = a • p + (1-a) • z := by
  have hD' : 0 < D := zero_lt_one.trans hD
  let a := D⁻¹
  have ha : 0 < a := inv_pos.mpr hD'
  have ha' : a < 1 := inv_lt_one_of_one_lt₀ hD
  have h1 : 0 < 1-a := sub_pos.mpr ha'
  refine ⟨a,ha,ha'.le,(1-a)⁻¹ • (q - a • p),⟨?_,?_⟩,?_⟩
  · filter_upwards [h,Lp.coeFn_smul (1-a)⁻¹ (q - a • p),Lp.coeFn_sub q (a • p),
      Lp.coeFn_smul a p] with x hx he hs hsm
    rw [he,Pi.smul_apply,hs,Pi.sub_apply,hsm,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr h1).le (sub_nonneg.mpr ((inv_mul_le_iff₀ hD').mpr hx))
  · rw [map_smul,map_sub,map_smul,hp.2,hq.2,smul_eq_mul,smul_eq_mul,mul_one,
        inv_mul_cancel₀ h1.ne']
  · rw [smul_inv_smul₀ h1.ne',add_sub_cancel]

/-- Positivity almost everywhere is sufficient, with no uniform
positive lower bound and no regularity assumption on the density. -/
theorem positive_mixtures (hq : q ∈ densities μ) (hpos : ∀ᵐ x ∂μ, 0 < q x) :
    Mixtures (densities μ) q := by
  intro p hp
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := ((tail_small hp hpos).eventually
    (gt_mem_nhds (half_pos hε))).exists
  let r := tail p q n
  let w := (p-r) + ‖r‖ • q
  have ev : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ ((n:ℝ) + ‖r‖ + 2) * q x := by
    filter_upwards [hp.1,hq.1,tail_eval p q n,Lp.coeFn_add (p-r) (‖r‖ • q),
      Lp.coeFn_sub p r,Lp.coeFn_smul ‖r‖ q] with x hx hy hr hw he hc
    change r x = _ at hr
    unfold w
    rw [hw,Pi.add_apply,he,Pi.sub_apply,hc,Pi.smul_apply,smul_eq_mul,hr]
    have hb : max (p x - (n:ℝ)*q x) 0 ≤ p x :=
      max_le (sub_le_self _ (by positivity)) hx
    exact ⟨add_nonneg (sub_nonneg.mpr hb) (by positivity),
      by linarith [le_max_left (p x - (n:ℝ)*q x) 0]⟩
  have hr' : ∀ᵐ x ∂μ, 0 ≤ r x := by
    filter_upwards [tail_eval p q n] with x hx
    exact hx.symm ▸ le_max_right _ _
  have hw : w ∈ densities μ := by
    refine ⟨ev.mono fun x h => h.1,?_⟩
    unfold w
    rw [map_add,map_sub,map_smul,hp.2,hq.2,mass _ hr',smul_eq_mul,mul_one,sub_add_cancel]
  have hD : (1:ℝ) < (n:ℝ)+‖r‖+2 := by linarith [norm_nonneg r,Nat.cast_nonneg (α := ℝ) n]
  refine ⟨w,⟨hw,reverse_mix hw hq _ hD (ev.mono fun x h => h.2)⟩,?_⟩
  rw [dist_eq_norm,show p - w = r - ‖r‖ • q by unfold w;abel]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),← mass _ hq.1,hq.2,mul_one]
  change ‖r‖ < ε/2 at hn
  linarith

variable {U F : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    [ContinuousAdd U] [ContinuousSMul ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {C : Set U} {j : U →L[ℝ] (α →₁[μ] ℝ)}

/-- Finite matching for a family of actions on densities. The same
transformation meets every coordinate and the full L¹ error bound. -/
theorem density_transport {ι : Type*} (g : ι → (α →₁[μ] ℝ) → (α →₁[μ] ℝ))
    (hp : p ∈ densities μ) (hq : q ∈ densities μ)
    (hC : Convex ℝ C) (dense : densities μ ⊆ closure (j '' C))
    (himg : ∀ i, g i p ∈ densities μ)
    (hpos : ∀ i, ∀ᵐ x ∂μ, 0 < g i p x)
    (hmove : ∀ a ∈ C, ∃ V : U → ι,
      ContinuousOn (fun c => g (V c) p) C ∧
      ∀ c ∈ C, g (V c) (j a) = j c ∧ dist (g (V c) p) (g (V c) (j a)) ≤ dist p (j a))
    (A : (α →₁[μ] ℝ) →L[ℝ] F) :
    ((∃ i, A (g i p) = A q) ↔ A q ∈ intrinsicInterior ℝ (A '' densities μ)) ∧
    ((A q ∈ intrinsicInterior ℝ (A '' densities μ) ∨ (∀ᵐ x ∂μ, 0 < q x)) →
      ∀ ε : ℝ, 0 < ε → ∃ i, A (g i p) = A q ∧ dist (g i p) q < ε) := by
  have sub : range (fun i => g i p) ⊆ densities μ := by
    rintro _ ⟨i,rfl⟩
    exact himg i
  have mix : ∀ z ∈ range (fun i => g i p), Mixtures (densities μ) z := by
    rintro _ ⟨i,rfl⟩
    exact positive_mixtures (himg i) (hpos i)
  obtain ⟨h1,h2⟩ := criterion (densities_convex μ) hq
    ⟨2,fun _ h => densities_diameter h hq⟩ hC dense sub
    (of_transport g (dense hp) hmove) mix A
  constructor
  · rw [← h1]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨_,⟨i,rfl⟩,hi⟩
    · rintro ⟨_,⟨i,rfl⟩,hi⟩
      exact ⟨i,hi⟩
  · intro h ε hε
    have hi := h.elim id (fun hx => mixtures_interior (densities_convex μ) hq
      (positive_mixtures hq hx) A)
    obtain ⟨_,⟨⟨i,rfl⟩,he⟩,hd⟩ := Metric.mem_closure_iff.mp (h2 hi) ε hε
    exact ⟨i,he,by rwa [dist_comm]⟩

end Distribution
