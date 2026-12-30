import Distribution.Core

/-!
The unshifted version of the interpolation theorem, using mathlib's
intrinsicInterior. We also prove a criterion that yields the obstruction
at boundary observations from density of admissible reverse mixtures.
-/
open Set Metric Topology Filter
noncomputable section
namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P M : Set E} {y : E} {A : E →L[ℝ] F}

/-- The directional condition of the fixed-point proof is exactly
relative interior in the affine hull of the observations. -/
theorem relative_iff (hy : y ∈ P) :
    Relative P A y (affineSpan ℝ (A '' P)).direction ↔
      A y ∈ intrinsicInterior ℝ (A '' P) := by
  let D := affineSpan ℝ (A '' P)
  have dy : A y ∈ D := subset_affineSpan ℝ _ (mem_image_of_mem A hy)
  constructor
  · intro h
    obtain ⟨r,hr,hs⟩ := h.2
    refine mem_intrinsicInterior.mpr ⟨⟨A y,dy⟩,mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨r,hr,?_⟩),rfl⟩
    intro w hw
    have hv : w.val - A y ∈ D.direction := AffineSubspace.vsub_mem_direction w.property dy
    have hlt : ‖w.val - A y‖ < r := by
      rw [← dist_eq_norm]
      exact hw
    obtain ⟨x,hx,h⟩ := hs _ hv hlt
    exact ⟨x,hx,sub_left_inj.mp h⟩
  · intro h
    obtain ⟨w,hw,hwy⟩ := mem_intrinsicInterior.mp h
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
    refine ⟨fun x hx => AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ (mem_image_of_mem A hx)) dy, r,hr,?_⟩
    intro v hv hv'
    have hmem : v + A y ∈ D := AffineSubspace.vadd_mem_of_mem_direction hv dy
    have hin : (⟨v + A y,hmem⟩ : D) ∈ ball w r := by
      change dist (v + A y) w.val < r
      rwa [hwy,dist_eq_norm,add_sub_cancel_right]
    obtain ⟨x,hx,hx'⟩ := hr' hin
    exact ⟨x,hx,sub_eq_iff_eq_add.mpr hx'⟩

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    [ContinuousAdd U] [ContinuousSMul ℝ U]
    {C : Set U} {j : U →L[ℝ] E} [FiniteDimensional ℝ F]

/-- Every model with observations in the relative interior can be
approximated by allowed models observing those values exactly. -/
theorem finite_exact (hP : Convex ℝ P) (hy : y ∈ P)
    (bound : ∃ D : ℝ, ∀ x ∈ P, dist x y ≤ D)
    (hC : Convex ℝ C) (dense : P ⊆ closure (j '' C)) (sub : M ⊆ P)
    (hM : Approx C j M) (hi : A y ∈ intrinsicInterior ℝ (A '' P)) :
    y ∈ closure {z | z ∈ M ∧ A z = A y} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z,hz,he,h⟩ := interpolate hP hy bound hC dense sub hM
    ((relative_iff hy).mpr hi) ε hε
  exact ⟨z,⟨hz,he⟩,by rwa [dist_comm]⟩

/-- A geometric condition at q. Points which can occur with strictly
positive weight in a convex decomposition of q are dense in P. -/
def Mixtures (P : Set E) (q : E) : Prop :=
  P ⊆ closure {u | u ∈ P ∧ ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∃ z ∈ P,
      q = a • u + (1-a) • z}

/-- Density of reverse mixtures forces interior for every finite linear
measurement. This needs no finite-dimensional assumption on E. -/
theorem mixtures_interior (hP : Convex ℝ P) (hy : y ∈ P)
    (mix : Mixtures P y) (A : E →L[ℝ] F) :
    A y ∈ intrinsicInterior ℝ (A '' P) := by
  have cv : Convex ℝ (A '' P) := hP.linear_image A.toLinearMap
  obtain ⟨b,hb⟩ := Set.Nonempty.intrinsicInterior cv ⟨A y,mem_image_of_mem A hy⟩
  obtain ⟨x,hx,rfl⟩ := intrinsicInterior_subset hb
  obtain ⟨r,hr,hr'⟩ := ((relative_iff hx).mpr hb).2
  have hopen : A ⁻¹' ball (A x) (r/2) ∈ 𝓝 x :=
    A.continuous.continuousAt (ball_mem_nhds _ (half_pos hr))
  obtain ⟨u,⟨hu,a,ha,ha',z,hz,hy'⟩,hux⟩ :=
    ((mem_closure_iff_frequently.mp (mix hx)).and_eventually
      (eventually_mem_set.mpr hopen)).exists
  let D := affineSpan ℝ (A '' P)
  have diff (w u : E) (hw : w ∈ P) (hu : u ∈ P) : A w - A u ∈ D.direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (mem_image_of_mem A hw))
      (subset_affineSpan ℝ _ (mem_image_of_mem A hu))
  refine (relative_iff hy).mp ⟨fun w hw => diff w y hw hy,a*(r/2),by positivity,?_⟩
  intro v hv hv'
  have hsv : ‖a⁻¹ • v‖ < r/2 := by
    rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_lt_iff₀ ha]
  have hdir := D.direction.add_mem (diff u x hu hx) (D.direction.smul_mem a⁻¹ hv)
  have hux' : ‖A u - A x‖ < r/2 := by rw [← dist_eq_norm];exact hux
  obtain ⟨w,hw,hw'⟩ := hr' _ hdir
    ((norm_add_le _ _).trans_lt ((add_lt_add hux' hsv).trans_eq (add_halves r)))
  have hw'' : A w - A u = a⁻¹ • v := by
    rw [sub_eq_iff_eq_add.mp hw']
    abel
  refine ⟨a • w + (1-a) • z,hP hw hz ha.le (sub_nonneg.mpr ha') (by ring),?_⟩
  rw [hy',map_add,map_add,map_smul,map_smul,map_smul,add_sub_add_right_eq_sub,
      ← smul_sub,hw'',smul_inv_smul₀ ha.ne']

/-- Exact interpolation or impossibility, with all ideal models sharing
an interior response covered by the same conclusion. -/
theorem criterion (hP : Convex ℝ P) (hy : y ∈ P)
    (bound : ∃ D : ℝ, ∀ x ∈ P, dist x y ≤ D)
    (hC : Convex ℝ C) (dense : P ⊆ closure (j '' C)) (sub : M ⊆ P)
    (hM : Approx C j M) (mix : ∀ z ∈ M, Mixtures P z)
    (A : E →L[ℝ] F) :
    ((∃ z ∈ M, A z = A y) ↔ A y ∈ intrinsicInterior ℝ (A '' P)) ∧
    (A y ∈ intrinsicInterior ℝ (A '' P) → y ∈ closure {z | z ∈ M ∧ A z = A y}) := by
  have hi := finite_exact hP hy bound hC dense sub hM (A := A)
  refine ⟨⟨?_,?_⟩,hi⟩
  · rintro ⟨z,hz,he⟩
    rw [← he]
    exact mixtures_interior hP (sub hz) (mix _ hz) A
  · intro h
    obtain ⟨z,hz,_⟩ := Metric.mem_closure_iff.mp (hi h) 1 one_pos
    exact ⟨z,hz.1,hz.2⟩

end Distribution
