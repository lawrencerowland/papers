import Water.Optimal

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

/-! Removal of the uniform room assumption for an individual terrain
and an optimality statement with all quantifiers explicit. -/

variable {ω : ℝ → ℝ} {f : ℂ → ℝ} {M R s c : ℝ} {P Q : ℂ}

theorem some_room (hf : ContinuousOn f disc) (hp : InteriorPass f P Q s) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ Room f P Q s R := by
  let S := disc ∩ f ⁻¹' {s}
  have hs : IsCompact S :=
    disc_compact.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed disc_closed isClosed_singleton) inter_subset_left
  let g := fun x : ℂ => min (1-dist x 0) (min (dist P x) (dist Q x))
  have hg : Continuous g := (continuous_const.sub (continuous_id.dist continuous_const)).min
    ((continuous_const.dist continuous_id).min (continuous_const.dist continuous_id))
  obtain ⟨r,hr,hl⟩ := hs.exists_forall_le' hg.continuousOn (a := 0) (by
    rintro x ⟨hx,hx'⟩
    change f x = s at hx'
    have hi := lt_of_le_of_ne (mem_closedBall.mp hx)
      (fun he => hp.boundary ⟨x,mem_sphere.mpr he,hx'⟩)
    have hP : P ≠ x := fun he => hp.left_lt.ne (hx'.symm.trans (congrArg f he.symm))
    have hQ : Q ≠ x := fun he => hp.right_lt.ne (hx'.symm.trans (congrArg f he.symm))
    exact lt_min (sub_pos.mpr hi) (lt_min (dist_pos.mpr hP) (dist_pos.mpr hQ)))
  refine ⟨min r 1,lt_min hr one_pos,min_le_right _ _,?_⟩
  intro x hx he _
  have hh := le_min_iff.mp ((min_le_left r 1).trans (hl x ⟨inside_subset hx,he⟩))
  refine ⟨?_,le_min_iff.mp hh.2⟩
  intro z hz
  apply mem_ball.mpr
  linarith [dist_triangle z x 0,mem_ball.mp hz,hh.1]

/-- A single constant in front of the truncated integral, with an
additive loss allowed to depend on the terrain and the declared budget. -/
def Valid (ω : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ (f : ℂ → ℝ) (P Q : ℂ) (s M : ℝ), 0 < M → Budget ω M f →
    InteriorPass f P Q s → ∃ K : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      c/M * J ω (radius ω (ε/M)) - K ≤ density (law f) s ε

theorem leading (hw : Modulus ω) : Valid ω (4/π) := by
  intro f P Q s M hM hf hp
  obtain ⟨R,hR,hR',hr⟩ := some_room hf.cont hp
  have hsmall := hw.primitive_pos (show 0 < R/256 by positivity) (by linarith)
  have hs := hw.primitive_pos one_pos le_rfl
  refine ⟨4/π/M * Real.log (256/R),?_⟩
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hsmall hM),Ioo_mem_nhdsGT (mul_pos hs hM)]
    with ε he he'
  have h1 := (div_lt_iff₀ hM).mpr he'.2
  have h2 := hw.radius_lt (show 0 < R/256 by positivity)
    (by linarith) (div_pos he.1 hM) ((div_lt_iff₀ hM).mpr he.2)
  have h3 := additive_band hf hw hM hp hr hR' he.1 h1 (by linarith)
  rw [mul_sub,show 4/(π*M) = 4/π/M by ring] at h3
  exact h3

theorem maximal (hw : Modulus ω) (hdiv : osgood ω = ⊤) (hc : Valid ω c) : c ≤ 4/π := by
  by_contra! hn
  obtain ⟨K,hK⟩ := hc (Model.terrain ω) Model.peak (-Model.peak) 0 1 one_pos
    (Model.budget hw) (Model.interior_pass hw)
  have ht : Tendsto (fun ε => J ω (radius ω ε)) (𝓝[>] 0) atTop :=
    hw.osgood_tendsto hdiv one_pos le_rfl
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (1/256) :=
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/256)
  obtain ⟨ε,he,h1,h2⟩ := (hsmall.and (hK.and (ht.eventually
      (eventually_gt_atTop ((K+200/π)/(c-4/π)))))).exists
  rw [div_one,div_one] at h1
  have h3 := (div_lt_iff₀ (sub_pos.mpr hn)).mp h2
  linarith [Model.upper hw he.1 he.2.le]

/-- Every divergent modulus has the same largest universal coefficient. -/
theorem best_coefficient (hw : Modulus ω) (hdiv : osgood ω = ⊤) :
    IsGreatest {c : ℝ | Valid ω c} (4/π) :=
  ⟨leading hw,fun _ hc => maximal hw hdiv hc⟩

end Water
