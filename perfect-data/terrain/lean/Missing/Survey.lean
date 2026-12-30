import Missing.PairArea
import Missing.Pass

/-! Exact horizontal area on the physical square. Outside the two
specified rectangles the functions agree pointwise. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open Paired.Sard Paired.Layout Metric
variable {E : Set ℝ} {x y u v : ℝ}

open scoped ENNReal

namespace Plan
variable (P : Plan E) {p : Plane}

def crossing := P.nearXY ⁻¹' P.box 1
def basin := P.farXY ⁻¹' P.box 2
def changes := P.crossing ∪ P.basin
theorem crossing_meas : MeasurableSet P.crossing :=
  P.near_smooth.continuous.measurable (P.box_meas _)
theorem basin_meas : MeasurableSet P.basin :=
  P.far_smooth.continuous.measurable (P.box_meas _)
theorem changes_meas : MeasurableSet P.changes := P.crossing_meas.union P.basin_meas
theorem crossing_sub : P.crossing ⊆ central :=
  fun _ hp => P.near_zone (P.box_sub (b := 1) (by norm_num) hp)
theorem basin_sub : P.basin ⊆ remote :=
  fun _ hp => P.far_zone (P.box_sub (b := 2) le_rfl hp)
theorem disjoint : Disjoint P.crossing P.basin :=
  disjoint_left.mpr (fun _ hc hr => separate (P.crossing_sub hc) (P.basin_sub hr))

end Plan

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {p : Plane} {x y u v : ℝ}

theorem crossing_value (hp : p ∈ P.crossing) :
    W.hill p = P.reheight (P.nearXY p).1 (W.R (P.nearXY p).2) := by
  have hu : (P.nearXY p).1^2 ≤ 1+P.A₀ := hp.1
  have hv : |(P.nearXY p).2| ≤ 1 := abs_le.mpr hp.2
  rw [W.central_eq (P.crossing_sub hp),W.firstPatch.active P hu
    (hv.trans (by norm_num))]
  rfl

theorem basin_value (hp : p ∈ P.basin) :
    W.hill p = P.reheight (P.farXY p).1 (W.T (P.farXY p).2) := by
  have hu : (P.farXY p).1^2 ≤ 1+P.A₀ := hp.1
  have hv : (P.farXY p).2 ∈ Icc (-1:ℝ) 2 := hp.2
  rw [W.remote_eq (P.basin_sub hp),W.secondPatch.active P hu
    (abs_le.mpr ⟨by linarith [hv.1],hv.2⟩)]
  rfl

theorem constant_part (V : Cut P) (hp : p ∉ P.changes) : W.hill p = V.hill p := by
  have hc : P.nearXY p ∉ P.box 1 := fun h => hp (Or.inl h)
  have hr : P.farXY p ∉ P.box 2 := fun h => hp (Or.inr h)
  let a := P.nearXY p
  let b := P.farXY p
  have h₁ : P.χ (a.1^2)*W.R a.2 = P.χ (a.1^2)*V.R a.2 := by
    rcases le_or_gt 1 |a.2| with h|h
    · rw [W.R_far h,V.R_far h]
    have hu : 1+P.A₀ ≤ a.1^2 := le_of_not_gt (fun hx => hc ⟨hx.le,abs_le.mp h.le⟩)
    rw [P.χ_zero hu,zero_mul,zero_mul]
  have h₂ : P.χ (b.1^2)*W.T b.2 = P.χ (b.1^2)*V.T b.2 := by
    rcases le_or_gt b.2 (-1) with h|h
    · rw [W.T_before h,V.T_before h]
    rcases le_or_gt 2 b.2 with h'|h'
    · rw [W.T_after h',V.T_after h']
    have hu : 1+P.A₀ ≤ b.1^2 := le_of_not_gt (fun hx => hr ⟨hx.le,h.le,h'.le⟩)
    rw [P.χ_zero hu,zero_mul,zero_mul]
  unfold hill land Patch.adjust Patch.excess
  simp only [firstPatch,secondPatch]
  dsimp only [a,b] at h₁ h₂
  rw [h₁,h₂]

theorem changes_area {J : Set ℝ} (hJ : MeasurableSet J) :
    volume ((W.hill ⁻¹' J ∩ frame) ∩ P.changes) =
    P.factor * (volume (P.portion W.R 1 J)+volume (P.portion W.T 2 J)) := by
  have h₁ : (W.hill ⁻¹' J ∩ frame) ∩ P.crossing = P.nearXY ⁻¹' P.portion W.R 1 J := by
    ext q
    constructor
    · rintro ⟨⟨h,_⟩,hc⟩
      exact ⟨hc,by change W.hill q ∈ J at h; rw [W.crossing_value hc] at h; exact h⟩
    rintro ⟨hc,h⟩
    exact ⟨⟨show W.hill q ∈ J by rw [W.crossing_value hc]; exact h,
      central_sub (P.crossing_sub hc)⟩,hc⟩
  have h₂ : (W.hill ⁻¹' J ∩ frame) ∩ P.basin = P.farXY ⁻¹' P.portion W.T 2 J := by
    ext q
    constructor
    · rintro ⟨⟨h,_⟩,hc⟩
      exact ⟨hc,by change W.hill q ∈ J at h; rw [W.basin_value hc] at h; exact h⟩
    rintro ⟨hc,h⟩
    exact ⟨⟨show W.hill q ∈ J by rw [W.basin_value hc]; exact h,
      remote_sub (P.basin_sub hc)⟩,hc⟩
  have hm := ((W.hill_smooth.continuous.measurable hJ).inter
    (show MeasurableSet frame from measurableSet_Icc)).inter P.basin_meas
  rw [Plan.changes,inter_union_distrib_left,measure_union
    (P.disjoint.mono inter_subset_right inter_subset_right) hm,h₁,h₂,P.area_near,
    P.area_far (P.portion_meas W.T_smooth.continuous 2 hJ),mul_add]

/-- Exactly the same distribution of height for any two selected cuts. -/
theorem area_equal (V : Cut P) : Measure.map W.hill ground = Measure.map V.hill ground := by
  ext J hJ
  have ho : (W.hill ⁻¹' J ∩ frame) \ P.changes = (V.hill ⁻¹' J ∩ frame) \ P.changes := by
    ext p
    by_cases hp : p ∈ P.changes
    · simp [hp]
    simp [W.constant_part V hp]
  rw [Measure.map_apply W.hill_smooth.continuous.measurable hJ,
    Measure.map_apply V.hill_smooth.continuous.measurable hJ,ground,square_eq,
    Measure.restrict_apply' (show MeasurableSet frame from measurableSet_Icc),
    Measure.restrict_apply' (show MeasurableSet frame from measurableSet_Icc),
    ← measure_inter_add_diff _ P.changes_meas,← measure_inter_add_diff
      (V.hill ⁻¹' J ∩ frame) P.changes_meas,
    W.changes_area hJ,V.changes_area hJ,ho,W.pair_area V hJ]

end Cut

end Missing
