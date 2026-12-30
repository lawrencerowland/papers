import Missing.Terrain
import Missing.Law

/-! Fubini calculation in auxiliary coordinates. The area scaling of the
two charts agrees, and at each common transverse coordinate the same
function is applied to both one-dimensional measures. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open Paired.Sard Paired.Layout Metric
variable {E : Set ℝ} {x y u v : ℝ}

open scoped ENNReal

namespace Plan
variable (P : Plan E) {S : Set Plane}

def shear (q : Plane) : Plane := (q.2,P.D₀*(3/2)-2*q.2^2-q.1)
theorem shear_area (hS : MeasurableSet S) :
    volume (P.shear ⁻¹' S) = volume S := by
  have hm : Measurable P.shear := by unfold shear; fun_prop
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm (hm hS),Measure.prod_apply hS]
  apply lintegral_congr
  intro y
  exact (flip_preserves (P.D₀*(3/2)-2*y^2)).measure_preimage
    ((measurable_prodMk_left hS).nullMeasurableSet)

theorem far_is_shear : P.farXY = P.shear ∘ P.nearXY := by
  funext p
  rw [Function.comp_apply,P.near_eq,farXY,shear]
  simp only
  congr 1
  ring

def factor := ENNReal.ofReal |(P.D₀ ^ Module.finrank ℝ Plane)⁻¹|

theorem area_near (S : Set Plane) :
    volume (P.nearXY ⁻¹' S) = P.factor * volume S :=
  Measure.addHaar_preimage_smul volume P.Dpos.ne' S

theorem area_far (hS : MeasurableSet S) :
    volume (P.farXY ⁻¹' S) = P.factor * volume S := by
  rw [P.far_is_shear,preimage_comp,P.area_near,P.shear_area hS]

def box (b : ℝ) := {u : ℝ | u^2 ≤ 1+P.A₀} ×ˢ Icc (-1:ℝ) b

theorem box_meas (b : ℝ) : MeasurableSet (P.box b) :=
  (isClosed_le (continuous_id'.pow 2) continuous_const).measurableSet.prod measurableSet_Icc

theorem box_sub {q : Plane} {b : ℝ} (hb : b ≤ 2) (hq : q ∈ P.box b) :
    q ∈ P.zone := by
  have h₁ : q.1^2 ≤ 1+P.A₀ := hq.1
  have h₂ : q.2 ∈ Icc (-1:ℝ) b := hq.2
  exact ⟨by linarith [P.big],abs_le.mpr ⟨by linarith [h₂.1],by linarith [h₂.2]⟩⟩

def reheight (u z : ℝ) := P.Φ (u^2+P.χ (u^2)*z)
def portion (G : ℝ → ℝ) (b : ℝ) (J : Set ℝ) :=
  P.box b ∩ (fun q : Plane => P.reheight q.1 (G q.2)) ⁻¹' J

variable {G : ℝ → ℝ} {J : Set ℝ} {b : ℝ}

theorem portion_meas (hG : Continuous G) (b : ℝ) (hJ : MeasurableSet J) :
    MeasurableSet (P.portion G b J) := by
  have hφ := P.Φ_smooth.continuous
  have hχ := P.χ_smooth.continuous
  have hc : Continuous (fun q : Plane => P.reheight q.1 (G q.2)) := by
    unfold reheight
    fun_prop
  exact (P.box_meas b).inter (hc.measurable hJ)

theorem one_line (hu : u^2 ≤ 1+P.A₀) (hG : Continuous G) (b : ℝ) (hJ : MeasurableSet J) :
    volume (Prod.mk u ⁻¹' P.portion G b J) =
      lineLaw G (-1) b (P.reheight u ⁻¹' J) := by
  have hm : MeasurableSet (P.reheight u ⁻¹' J) :=
    (P.Φ_smooth.continuous.comp (continuous_const.add
      (continuous_const.mul continuous_id))).measurable hJ
  rw [lineLaw,Measure.map_apply hG.measurable hm,Measure.restrict_apply' measurableSet_Icc,
    inter_comm]
  congr 1
  ext v
  change ((u^2 ≤ 1+P.A₀ ∧ v ∈ Icc (-1:ℝ) b) ∧ P.reheight u (G v) ∈ J) ↔ _
  simp only [hu,true_and,mem_inter_iff,mem_preimage]

theorem no_line (hu : ¬ u^2 ≤ 1+P.A₀) (G : ℝ → ℝ) (b : ℝ) (J : Set ℝ) :
    volume (Prod.mk u ⁻¹' P.portion G b J) = 0 := by
  have h : Prod.mk u ⁻¹' P.portion G b J = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ hx => hu hx.1.1)
  rw [h,measure_empty]

end Plan

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {p : Plane} {x y u v : ℝ}

theorem pair_area (V : Cut P) {J : Set ℝ} (hJ : MeasurableSet J) :
    volume (P.portion W.R 1 J) + volume (P.portion W.T 2 J) =
    volume (P.portion V.R 1 J) + volume (P.portion V.T 2 J) := by
  have hw := P.portion_meas W.R_smooth.continuous 1 hJ
  have hw' := P.portion_meas W.T_smooth.continuous 2 hJ
  have hv := P.portion_meas V.R_smooth.continuous 1 hJ
  have hv' := P.portion_meas V.T_smooth.continuous 2 hJ
  rw [Measure.volume_eq_prod,Measure.prod_apply hw,Measure.prod_apply hw',
    Measure.prod_apply hv,Measure.prod_apply hv',
    ← lintegral_add_left (measurable_measure_prodMk_left hw),
    ← lintegral_add_left (measurable_measure_prodMk_left hv)]
  apply lintegral_congr
  intro u
  by_cases hu : u^2 ≤ 1+P.A₀
  · rw [P.one_line hu W.R_smooth.continuous _ hJ,P.one_line hu W.T_smooth.continuous _ hJ,
      P.one_line hu V.R_smooth.continuous _ hJ,P.one_line hu V.T_smooth.continuous _ hJ,
      ← Measure.add_apply, ← Measure.add_apply, W.profiles_equal V]
  simp only [P.no_line hu]

end Cut

end Missing
