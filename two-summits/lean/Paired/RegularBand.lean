import Paired.SardTaylor
import Paired.Law
import MountainPasses.Family
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-! At a regular height a band has area at most a constant times its
width. The estimate uses only the strict derivative on a neighbourhood
and one-dimensional Lebesgue measure on each slice. -/
noncomputable section
open MeasureTheory Set Filter Metric Topology TwoSummits
open scoped ContDiff NNReal ENNReal
namespace Paired
open Sard

theorem square_eq : strip ×ˢ strip = frame := Icc_prod_Icc ..

def axis (b : Bool) (x y : ℝ) : Plane := if b then (x,y) else (y,x)

theorem axis_diff (b : Bool) (x y z : ℝ) :
    axis b x y - axis b x z = (y-z) • axis b 0 1 := by
  cases b <;> ext <;> simp [axis]

theorem axis_length (b : Bool) : ‖axis b 0 1‖ = 1 := by
  cases b <;> norm_num [axis,Prod.norm_def]

theorem slice_formula {A : Set Plane} (hA : MeasurableSet A) (b : Bool) :
    volume A = ∫⁻ x, volume (axis b x ⁻¹' A) := by
  rw [Measure.volume_eq_prod]
  cases b
  · exact Measure.prod_apply_symm hA
  exact Measure.prod_apply hA

variable {f : Plane → ℝ} {s ε c : ℝ} {U : Set Plane}

def slab (f : Plane → ℝ) (U : Set Plane) (s ε : ℝ) := U ∩ f ⁻¹' ball s ε

theorem transverse (hf : ContDiff ℝ ∞ f) {p : Plane} (hg : fderiv ℝ f p ≠ 0) :
    ∃ (b : Bool) (c : ℝ), 0 < c ∧ ∃ U ∈ 𝓝 p, IsOpen U ∧
      ∀ x y z, axis b x y ∈ U → axis b x z ∈ U →
        c*|y-z| ≤ |f (axis b x y) - f (axis b x z)| := by
  have hne : ∃ b, fderiv ℝ f p (axis b 0 1) ≠ 0 := by
    by_contra! h
    apply hg
    apply ContinuousLinearMap.ext
    intro v
    rw [diff_coords]
    simp [dx,dy,show fderiv ℝ f p (1,0) = 0 from h false,
      show fderiv ℝ f p (0,1) = 0 from h true]
  obtain ⟨b,hb⟩ := hne
  let c := |fderiv ℝ f p (axis b 0 1)| / 2
  have hc : 0 < c := half_pos (abs_pos.mpr hb)
  obtain ⟨V,hV,hv⟩ := (hf.contDiffAt (x := p)).hasStrictFDerivAt (by simp)
    |>.approximates_deriv_on_nhds (c := ⟨c,hc.le⟩) (.inr hc)
  obtain ⟨U,hu,ho,hp⟩ := _root_.mem_nhds_iff.mp hV
  refine ⟨b,c,hc,U,ho.mem_nhds hp,ho,?_⟩
  intro x y z hy hz
  have h := hv _ (hu hy) _ (hu hz)
  rw [axis_diff,norm_smul,axis_length,map_smul,smul_eq_mul,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_one] at h
  have hl := abs_sub_abs_le_abs_sub ((y-z)*fderiv ℝ f p (axis b 0 1))
    (f (axis b x y) - f (axis b x z))
  rw [abs_mul,abs_sub_comm ((y-z)*_)] at hl
  change |f (axis b x y) - f (axis b x z) - (y-z)*fderiv ℝ f p (axis b 0 1)| ≤ c*|y-z| at h
  unfold c at *
  linarith

theorem slab_bound (hf : Continuous f) (hU : MeasurableSet U) (hu : U ⊆ frame)
    (hc : 0 < c) (b : Bool)
    (ht : ∀ x y z, axis b x y ∈ U → axis b x z ∈ U →
      c*|y-z| ≤ |f (axis b x y) - f (axis b x z)|)
    (s : ℝ) (he : 0 < ε) :
    volume (slab f U s ε) ≤ ENNReal.ofReal (16/c*ε) := by
  let S := slab f U s ε
  have hs : MeasurableSet S := hU.inter (hf.measurable measurableSet_ball)
  rw [slice_formula hs b]
  calc
    _ ≤ ∫⁻ _ in strip, ENNReal.ofReal (2 * (2*ε/c)) := by
      rw [← lintegral_indicator (show MeasurableSet strip from measurableSet_Icc)]
      apply lintegral_mono
      intro x
      by_cases h : x ∈ strip
      · rw [indicator_of_mem h]
        by_cases hn : (axis b x ⁻¹' S).Nonempty
        · obtain ⟨z,hz⟩ := hn
          rw [← Real.volume_closedBall z]
          apply measure_mono
          intro y hy
          have hq := ht x y z hy.1 hz.1
          have hv := dist_triangle_right (f (axis b x y)) (f (axis b x z)) s
          rw [Real.dist_eq] at hv
          rw [mem_closedBall,Real.dist_eq,le_div_iff₀ hc]
          linarith [mem_ball.mp hy.2,mem_ball.mp hz.2]
        change volume (axis b x ⁻¹' S) ≤ _
        rw [not_nonempty_iff_eq_empty.mp hn,measure_empty]
        exact zero_le _
      rw [indicator_of_notMem h]
      have he' : axis b x ⁻¹' S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        apply h
        have hm := square_eq.symm ▸ hu hy.1
        cases b
        · exact hm.2
        exact hm.1
      change volume (axis b x ⁻¹' S) ≤ 0
      rw [he',measure_empty]
    _ = _ := by
      rw [setLIntegral_const,strip,Real.volume_Icc,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(2*ε/c))]
      congr 1
      ring

def BoundedBand (f : Plane → ℝ) (s : ℝ) (U : Set Plane) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), volume (slab f U s ε) ≤ ENNReal.ofReal (C * ε)

theorem regular_area (hf : ContDiff ℝ ∞ f) (hr : ∀ p ∈ frame, f p = s → fderiv ℝ f p ≠ 0) :
    BoundedBand f s frame := by
  apply frame_compact.induction_on (p := BoundedBand f s)
  · exact ⟨0,le_rfl,by simp [slab]⟩
  · intro A B h hB
    obtain ⟨C,hc,hh⟩ := hB
    refine ⟨C,hc,?_⟩
    filter_upwards [hh] with ε he
    exact (measure_mono (inter_subset_inter_left _ h)).trans he
  · intro A B hA hB
    obtain ⟨C,hc,hh⟩ := hA
    obtain ⟨D,hd,hi⟩ := hB
    refine ⟨C+D,by positivity,?_⟩
    filter_upwards [hh,hi,self_mem_nhdsWithin] with ε ha hb he
    change 0 < ε at he
    rw [slab,union_inter_distrib_right,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le _ _).trans (add_le_add ha hb)
  intro p hp
  by_cases h : f p = s
  · obtain ⟨b,c,hc,U,hU,ho,ht⟩ := transverse hf (hr p hp h)
    refine ⟨U ∩ frame,by rw [inter_comm]; exact inter_mem_nhdsWithin _ hU,16/c,by positivity,?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact slab_bound hf.continuous (ho.measurableSet.inter measurableSet_Icc)
      inter_subset_right hc b (fun x y z hy hz => ht x y z hy.1 hz.1) _ he
  have hh := half_pos (dist_pos.mpr h)
  refine ⟨{x | dist (f p) s / 2 < dist (f x) s},mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const (hf.continuous.dist continuous_const)).mem_nhds
      (show dist (f p) s / 2 < dist (f p) s by linarith)),0,le_rfl,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hh] with ε he
  have he' : slab f {x | dist (f p) s / 2 < dist (f x) s} s ε = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (show dist (f p) s/2 < dist (f x) s from hx.1).not_ge
      ((mem_ball.mp hx.2).trans he.2).le
  rw [he',measure_empty]
  exact zero_le _

end Paired
