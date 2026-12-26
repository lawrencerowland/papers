import Water.Landscape

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses
open scoped ContDiff
open Probe
namespace Hills

/-! The examples satisfy common C² and curvature controls.
The Hessian, including its normalization at the saddle, is explicit. -/

variable {σ : ℝ → ℝ} {u : ℂ → ℝ}

theorem hessian_base (v w : ℂ) :
    fderiv ℝ (fderiv ℝ base) 0 v w = (7/2)*v.re*w.re - v.im*w.im := by
  have hd : Differentiable ℝ (fderiv ℝ base) :=
    (base_smooth.fderiv_right (m := 1) (by norm_cast)).differentiable le_rfl
  have dr : DifferentiableAt ℝ (fun z : ℂ => z.re) 0 := Complex.reCLM.differentiableAt
  have di : DifferentiableAt ℝ (fun z : ℂ => z.im) 0 := Complex.imCLM.differentiableAt
  have hD : DifferentiableAt ℝ (fun z : ℂ => den z.re) 0 := by
    unfold den
    fun_prop
  have hC : DifferentiableAt ℝ coeff 0 := by
    unfold coeff
    fun_prop
  have hL := ((hd 0).hasFDerivAt.clm_apply (hasFDerivAt_const w 0)).fun_mul
    (hD.hasFDerivAt.pow 2)
  have hR := (((Complex.reCLM.hasFDerivAt (x := 0)).const_mul 2).fun_mul
    hC.hasFDerivAt).mul_const w.re
  have hI := (((Complex.imCLM.hasFDerivAt (x := 0)).const_mul 2).fun_mul
    hD.hasFDerivAt).mul_const w.im
  have he : (fun z : ℂ => fderiv ℝ base z w * (den z.re)^2) =
      (fun z : ℂ => 2 * z.re * coeff z * w.re - 2 * z.im * den z.re * w.im) := by
    funext z
    rw [base_D]
    have hp := den_pos z.re
    field_simp
  have hx := hL.fderiv.symm.trans ((congrArg (fun f => fderiv ℝ f (0:ℂ)) he).trans
    (hR.sub hI).fderiv)
  have hv := DFunLike.congr_fun hx v
  norm_num [base_D,coeff,den,smul_eq_mul] at hv
  linarith only [hv]


theorem Tiny.hessian_at (hu : Tiny σ u) (v w : ℂ) :
    fderiv ℝ (fderiv ℝ (land u)) 0 v w = (7/2)*v.re*w.re - v.im*w.im := by
  obtain ⟨r,hr,hq⟩ := hu.core
  have hh : fderiv ℝ u =ᶠ[𝓝 0] fderiv ℝ (fun _ : ℂ => u 0) :=
    (hq.const (by simpa using hr)).fderiv
  have he : fderiv ℝ (land u) =ᶠ[𝓝 0] fderiv ℝ base := by
    filter_upwards [hh] with z hz
    rw [hu.land_D,hz]
    simp
  rw [he.fderiv_eq,hessian_base]

theorem common_gap :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {σ : ℝ → ℝ} {u : ℂ → ℝ}, Tiny σ u →
      ∀ z ∈ disc, land u z ∈ Icc (35/100) (65/100) →
        γ*‖z‖ ≤ ‖fderiv ℝ (land u) z‖ := by
  let S := disc ∩ {z : ℂ | 1/32 ≤ ‖z‖} ∩ base ⁻¹' Icc (35/100) (65/100)
  have hc : IsCompact S := (disc_compact.inter_right
    (isClosed_le continuous_const continuous_norm)).inter_right
    (isClosed_Icc.preimage base_smooth.continuous)
  have hp (z : ℂ) (hz : z ∈ S) : 0 < ‖fderiv ℝ base z‖ := by
    obtain ⟨⟨hd,hz⟩,hb⟩ := hz
    apply norm_pos_iff.mpr
    intro he
    rcases (base_critical hd).mp he with h|h
    · change 1/32 ≤ ‖z‖ at hz
      norm_num [h] at hz
    have h1 : base z ≤ 65/100 := hb.2
    linarith [(base_peaks z).2.mpr h]
  obtain ⟨a,ha,hl⟩ := hc.exists_forall_le'
    (base_smooth.continuous_fderiv (by norm_cast)).norm.continuousOn hp
  refine ⟨min a (1/4),by positivity,?_⟩
  intro σ u hu z hz h
  rcases lt_or_ge (1/32) ‖z‖ with hd|hd
  · rw [hu.out_deriv hd]
    rw [hu.land_out hd.le] at h
    have hn : ‖z‖ ≤ 1 := by simpa [disc] using hz
    apply le_trans _ (hl z ⟨⟨hz,hd.le⟩,h⟩)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
      (mul_le_of_le_one_right ha.le hn)
  apply le_trans _ (hu.gradient hd)
  linarith [mul_le_mul_of_nonneg_right (min_le_right a (1/4)) (norm_nonneg z)]

theorem common_bounds :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {σ : ℝ → ℝ} {u : ℂ → ℝ}, Modulus σ → Tiny σ u →
      (∀ z ∈ disc, ‖fderiv ℝ (land u) z‖ ≤ K ∧ ‖H2 (land u) z‖ ≤ K) ∧
      ∀ x ∈ disc, ∀ y ∈ disc, dist x y ≤ 1 →
        ‖H2 (land u) x - H2 (land u) y‖ ≤ K*σ (dist x y) := by
  obtain ⟨A,hA⟩ := disc_compact.exists_bound_of_continuousOn
    (base_smooth.continuous_fderiv (by norm_cast)).continuousOn
  obtain ⟨B,hB⟩ := disc_compact.exists_bound_of_continuousOn
    (base_smooth.continuous_iteratedFDeriv (m := 2) (by norm_cast)).continuousOn
  obtain ⟨C,hC⟩ := disc_compact.exists_bound_of_continuousOn
    (base_smooth.continuous_iteratedFDeriv (m := 3) (by norm_cast)).continuousOn
  let K := max 1 (max (A+1) (max (B+1) (C+2)))
  have h1 : 1 ≤ K := le_max_left _ _
  have h2 : A+1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : B+1 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h4 : C+2 ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨K,h1,?_⟩
  intro σ u hw hu
  have he (z : ℂ) : H2 (land u) z = H2 base z + H2 u z :=
    iteratedFDeriv_add_apply (base_smooth.contDiffAt.of_le (by norm_cast))
      (hu.smooth.contDiffAt.of_le (by norm_cast))
  constructor
  · intro z hz
    have hn : ‖z‖ ≤ 1 := by simpa [disc] using hz
    rw [hu.land_D,he]
    constructor
    · apply (norm_add_le _ _).trans
      linarith [hu.deriv z,hA z hz]
    apply (norm_add_le _ _).trans
    have hh : ‖H2 base z‖ ≤ B := hB z hz
    linarith [hu.bounded z]
  intro x hx y hy hd
  rw [he,he,add_sub_add_comm]
  have hdiff : Differentiable ℝ (H2 base) :=
    base_smooth.differentiable_iteratedFDeriv (by norm_cast)
  have hbd (z : ℂ) (hz : z ∈ disc) : ‖fderiv ℝ (H2 base) z‖ ≤ C := by
    rw [H2,norm_fderiv_iteratedFDeriv]
    exact hC z hz
  have hh := disc_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hdiff z) hbd hy hx
  rw [← dist_eq_norm_sub x y] at hh
  have hw' := hw.id_le ⟨dist_nonneg,hd⟩
  have hc : 0 ≤ C := (norm_nonneg (fderiv ℝ (H2 base) x)).trans (hbd x hx)
  apply (norm_add_le _ _).trans
  linarith [hu.mod x y hd,mul_le_mul_of_nonneg_left hw' hc,
    mul_le_mul_of_nonneg_right h4 (dist_nonneg.trans hw')]


/-- The controls in the query obstruction are uniform even as the number
of readings grows. No topological or analytic assumptions are made on
the deterministic decision rule. -/
structure Controlled (σ : ℝ → ℝ) (K γ : ℝ) (f : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  boundary : ∀ z ∈ sphere (0:ℂ) 1, f z = 0
  nonneg : ∀ z ∈ disc, 0 ≤ f z
  peaks : ∀ z ∈ disc, f z ≤ 1 ∧ (f z = 1 ↔ z = peak ∨ z = -peak)
  critical : ∀ z ∈ disc, fderiv ℝ f z = 0 ↔ z = 0 ∨ z = peak ∨ z = -peak
  pass : InteriorPass f peak (-peak) (f 0)
  range : f 0 ∈ Icc (45/100) (55/100)
  hessian : ∀ v w : ℂ, fderiv ℝ (fderiv ℝ f) 0 v w = (7/2)*v.re*w.re - v.im*w.im
  bounds : ∀ z ∈ disc, ‖fderiv ℝ f z‖ ≤ K ∧ ‖H2 f z‖ ≤ K
  modulus : ∀ x ∈ disc, ∀ y ∈ disc, dist x y ≤ 1 →
    ‖H2 f x - H2 f y‖ ≤ K*σ (dist x y)
  gap : ∀ z ∈ disc, f z ∈ Icc (35/100) (65/100) → γ*‖z‖ ≤ ‖fderiv ℝ f z‖
  walk : JoinedIn (high f (f 0)) peak (-peak)
  forced : ∀ p : Path peak (-peak), Set.range p ⊆ high f (f 0) → (0:ℂ) ∈ Set.range p

theorem controls :
    ∃ K γ : ℝ, 1 ≤ K ∧ 0 < γ ∧ ∀ {σ : ℝ → ℝ} {u : ℂ → ℝ}, Modulus σ →
      Tiny σ u → Controlled σ K γ (land u) := by
  obtain ⟨K,hK,hb⟩ := common_bounds
  obtain ⟨γ,hγ,hg⟩ := common_gap
  refine ⟨K,γ,hK,hγ,?_⟩
  intro σ u hw hu
  obtain ⟨ha,hb⟩ := hb hw hu
  refine ⟨hu.smooth_land,fun _ => hu.boundary,fun _ => hu.nonneg,fun z _ => hu.peaks z,
    fun _ => hu.critical,hu.interior_pass,?_,hu.hessian_at,ha,hb,hg hu,hu.bridge,
    hu.through_zero⟩
  have hh := hu.small (z := 0) (by norm_num)
  constructor <;> linarith

end Hills
end Water
