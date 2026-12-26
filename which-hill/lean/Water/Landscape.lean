import Water.Base

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses
open scoped ContDiff
open Probe
namespace Hills

/-! Actual landscapes used in the indistinguishability construction.
All have identical peak locations and heights, and a common saddle site.
The value at the site is verified against the supremum over all paths. -/

def land (u : ℂ → ℝ) : ℂ → ℝ := base + u
def saddle (u : ℂ → ℝ) := passHeight (land u) peak (-peak)
def observe (u : ℂ → ℝ) := dry (land u)

variable {u : ℂ → ℝ} {σ : ℝ → ℝ} {z : ℂ}

@[simp] theorem land_apply (u : ℂ → ℝ) (z : ℂ) : land u z = base z + u z := rfl

theorem Tiny.smooth_land (hu : Tiny σ u) : ContDiff ℝ ∞ (land u) := base_smooth.add hu.smooth

theorem Tiny.land_D (hu : Tiny σ u) (z : ℂ) :
    fderiv ℝ (land u) z = fderiv ℝ base z + fderiv ℝ u z :=
  fderiv_add (base_smooth.differentiable (by norm_cast) z)
    (hu.smooth.differentiable (by norm_cast) z)

theorem Tiny.land_out (hu : Tiny σ u) (hz : 1/32 ≤ ‖z‖) : land u z = base z := by
  rw [land_apply,hu.outside _ hz,add_zero]

theorem Tiny.out_deriv (hu : Tiny σ u) (hz : 1/32 < ‖z‖) :
    fderiv ℝ (land u) z = fderiv ℝ base z := by
  apply EventuallyEq.fderiv_eq
  filter_upwards [(continuous_norm.continuousAt (x := z)).preimage_mem_nhds
    (Ioi_mem_nhds hz)] with y hy
  exact hu.land_out (le_of_lt hy)

theorem Tiny.boundary (hu : Tiny σ u) (hz : z ∈ sphere (0:ℂ) 1) : land u z = 0 := by
  rw [hu.land_out (by have : ‖z‖ = 1 := by simpa using hz
                      linarith),base_boundary hz]

theorem Tiny.shift (hu : Tiny σ u) (hz : ‖z‖ ≤ 1/32) :
    |land u z - land u 0| ≤ 5 * ‖z‖^2 := by
  rw [land_apply,land_apply,base_zero,abs_le]
  have h := abs_le.mp (hu.value z)
  have hg := abs_le.mp (base_near hz)
  constructor <;> linarith [sq_nonneg ‖z‖]

theorem Tiny.small (hu : Tiny σ u) (hz : ‖z‖ ≤ 1/32) :
    49/100 ≤ land u z ∧ land u z ≤ 51/100 := by
  have hh := abs_le.mp (hu.shift hz)
  rw [land_apply u 0,base_zero] at hh
  have h := abs_le.mp hu.center
  constructor <;> nlinarith [norm_nonneg z]

theorem Tiny.nonneg (hu : Tiny σ u) (hz : z ∈ disc) : 0 ≤ land u z := by
  rcases le_total ‖z‖ (1/32) with h|h
  · exact (by norm_num : (0:ℝ) ≤ 49/100).trans (hu.small h).1
  rw [hu.land_out h]
  exact base_nonneg hz

theorem Tiny.peaks (hu : Tiny σ u) (z : ℂ) :
    land u z ≤ 1 ∧ (land u z = 1 ↔ z = peak ∨ z = -peak) := by
  rcases le_total ‖z‖ (1/32) with h|h
  · have h1 : land u z < 1 := by linarith [(hu.small h).2]
    refine ⟨h1.le,iff_of_false h1.ne ?_⟩
    rintro (rfl|rfl) <;> norm_num at h
  rw [hu.land_out h]
  exact base_peaks _

theorem Tiny.gradient (hu : Tiny σ u) (hz : ‖z‖ ≤ 1/32) :
    ‖z‖/4 ≤ ‖fderiv ℝ (land u) z‖ := by
  rw [hu.land_D]
  have h := norm_sub_norm_le (fderiv ℝ base z) (-fderiv ℝ u z)
  rw [norm_neg,sub_neg_eq_add] at h
  linarith [base_gradient hz,hu.deriv z,norm_nonneg z]

theorem Tiny.critical (hu : Tiny σ u) (hz : z ∈ disc) :
    fderiv ℝ (land u) z = 0 ↔ z = 0 ∨ z = peak ∨ z = -peak := by
  rcases lt_or_ge (1/32) ‖z‖ with h|h
  · rw [hu.out_deriv h,base_critical hz]
  constructor
  · intro hd
    have hh := hu.gradient h
    rw [hd,norm_zero] at hh
    exact Or.inl (norm_le_zero_iff.mp (by linarith))
  rintro (rfl|rfl|rfl)
  · rw [hu.land_D,zero_deriv hu,add_zero,base_critical hz]
    exact Or.inl rfl
  all_goals norm_num at h

theorem Tiny.rise (hu : Tiny σ u) {x : ℝ} (hx : |x| ≤ 1/2) :
    land u 0 + x^2/2 ≤ land u (x:ℂ) := by
  have h := hu.value (x:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,abs_le] at h
  rw [land_apply,land_apply,base_zero]
  linarith [base_rise hx,sq_nonneg x]

theorem Tiny.fall (hu : Tiny σ u) (hz : z.re = 0) :
    land u z ≤ land u 0 - ‖z‖^2/4 := by
  rw [land_apply,land_apply,base_zero,base_vertical hz]
  linarith [(abs_le.mp (hu.value z)).2,sq_nonneg ‖z‖]

theorem Tiny.bridge (hu : Tiny σ u) : JoinedIn (high (land u) (land u 0)) peak (-peak) := by
  have hle : -(1/2:ℝ) ≤ 1/2 := by norm_num
  have hc := ((convex_Icc (𝕜 := ℝ) (-(1/2)) (1/2)).isPathConnected
    ⟨_,left_mem_Icc.mpr hle⟩).image Complex.continuous_ofReal
  refine (hc.joinedIn _ ⟨_,right_mem_Icc.mpr hle,rfl⟩
    _ ⟨_,left_mem_Icc.mpr hle,Complex.ofReal_neg _⟩).mono ?_
  rintro _ ⟨t,ht,rfl⟩
  have ht' := abs_le.mpr ht
  refine ⟨by simpa [disc,Complex.norm_real,Real.norm_eq_abs] using (show |t| ≤ 1 by linarith),?_⟩
  change land u 0 ≤ land u (t:ℂ)
  linarith [hu.rise ht',sq_nonneg t]

theorem crossing (γ : Path peak (-peak)) : ∃ z ∈ range γ, z.re = 0 :=
  (isPreconnected_range γ.continuous).intermediate_value
    (show -peak ∈ range γ from ⟨1,γ.target⟩) (show peak ∈ range γ from ⟨0,γ.source⟩)
    Complex.continuous_re.continuousOn (show (0:ℝ) ∈ Icc (-peak).re peak.re by norm_num)

theorem Tiny.through_zero (hu : Tiny σ u) (γ : Path peak (-peak))
    (hg : range γ ⊆ high (land u) (land u 0)) : (0:ℂ) ∈ range γ := by
  obtain ⟨z,hz,hx⟩ := crossing γ
  have hh := (hg hz).2
  have he : z = 0 := norm_le_zero_iff.mp (by nlinarith [hu.fall hx])
  exact he ▸ hz

theorem Tiny.saddle_eq (hu : Tiny σ u) : saddle u = land u 0 := by
  have hf := hu.smooth_land.continuous.continuousOn (s := disc)
  apply le_antisymm
  · apply csSup_le (minima_nonempty hf (inside_subset peak_inside.1)
      (inside_subset peak_inside.2))
    rintro m ⟨γ,_,hm⟩
    obtain ⟨z,hz,hx⟩ := crossing γ
    exact (hm.2 (mem_image_of_mem (land u) hz)).trans
      ((hu.fall hx).trans (sub_le_self _ (by positivity)))
  obtain ⟨γ,hγ⟩ := hu.bridge
  have hsub : range γ ⊆ disc := range_subset_iff.mpr (fun t => (hγ t).1)
  obtain ⟨m,hm⟩ := ((isCompact_range γ.continuous).image_of_continuousOn
    (hf.mono hsub)).exists_isLeast ((range_nonempty γ).image (land u))
  refine le_trans ?_ (le_csSup (minima_bdd _ _ _) ⟨γ,hsub,hm⟩)
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := hm.1
  exact (hγ t).2

theorem Tiny.interior_pass (hu : Tiny σ u) : InteriorPass (land u) peak (-peak) (land u 0) := by
  obtain ⟨ha,hb⟩ := hu.small (z := 0) (by norm_num)
  refine ⟨peak_inside.1,peak_inside.2,peak_ne,hu.saddle_eq.symm,?_,?_,?_⟩
  · rw [(hu.peaks peak).2.mpr (Or.inl rfl)]; linarith
  · rw [(hu.peaks (-peak)).2.mpr (Or.inr rfl)]; linarith
  rintro ⟨z,hz,he⟩
  linarith [hu.boundary hz]

end Hills
end Water
