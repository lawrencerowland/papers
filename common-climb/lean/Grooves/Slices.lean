import Grooves.Evidence
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

def SameSlice (a b : ℝ → ℝ) (S : Set ℝ) : Prop :=
    a '' S = b '' S ∧ Measure.map a (volume.restrict S) = Measure.map b (volume.restrict S)

namespace SameSlice
variable {a b c : ℝ → ℝ} {S T : Set ℝ} {z : ℝ}

theorem symm (h : SameSlice a b S) : SameSlice b a S := ⟨h.1.symm,h.2.symm⟩
theorem trans (h : SameSlice a b S) (k : SameSlice b c S) : SameSlice a c S :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem same (hm : MeasurableSet S) (e : ∀ y ∈ S, a y = b y) : SameSlice a b S := by
  refine ⟨Set.image_congr e,Measure.map_congr ?_⟩
  filter_upwards [ae_restrict_mem hm] with y hy
  exact e _ hy

theorem swap (ha : Measurable a) (hm : MeasurableSet S)
    (h : ∀ y : ℝ, z-y ∈ S ↔ y ∈ S) (e : ∀ y ∈ S, a (z-y) = b y) :
    SameSlice a b S := by
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨_,(h y).2 hy,by simpa only [sub_sub_cancel] using (e _ ((h y).2 hy)).symm⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,(h y).2 hy,e _ hy⟩
  have hp : MeasurePreserving (fun y : ℝ => z-y) (volume.restrict S) (volume.restrict S) := by
    have p := Measure.measurePreserving_sub_left (volume : Measure ℝ) z
    have hh : (fun y => z-y) ⁻¹' S = S := Set.ext h
    simpa only [hh] using p.restrict_preimage hm
  conv_lhs => rw [← hp.map_eq,Measure.map_map ha hp.measurable]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem hm] with y hy
  exact e _ hy

theorem union (ha : Measurable a) (hb : Measurable b) (hd : Disjoint S T)
    (ht : MeasurableSet T) (hs : SameSlice a b S) (hu : SameSlice a b T) :
    SameSlice a b (S ∪ T) := by
  constructor
  · rw [image_union,image_union,hs.1,hu.1]
  rw [Measure.restrict_union hd ht,Measure.map_add _ _ ha,Measure.map_add _ _ hb,hs.2,hu.2]

theorem complete (ha : Measurable a) (hb : Measurable b)
    (hs : MeasurableSet S) (ht : MeasurableSet T) (hd : Disjoint S T)
    (hi : S ∪ T ⊆ strip) (h₁ : SameSlice a b S) (h₂ : SameSlice a b T)
    (he : ∀ y ∈ strip, y ∉ S → y ∉ T → a y = b y) : SameSlice a b strip := by
  have hd' : Disjoint (S ∪ T) (strip \ (S ∪ T)) :=
    Set.disjoint_left.mpr fun _ h k => k.2 h
  have hu := union ha hb hd ht h₁ h₂
  have hh : MeasurableSet (strip \ (S ∪ T)) := measurableSet_Icc.diff (hs.union ht)
  have h₃ := same (a:=a) (b:=b) hh (fun y h => he y h.1
    (fun hs => h.2 (Or.inl hs)) (fun ht => h.2 (Or.inr ht)))
  have eq : (S ∪ T) ∪ (strip \ (S ∪ T)) = strip := by
    ext p
    simp only [Set.mem_union,Set.mem_diff]
    by_cases h : p ∈ S ∨ p ∈ T
    · exact iff_of_true (Or.inl h) (hi h)
    simp [h]
  rw [← eq]
  exact union ha hb hd' hh hu h₃

theorem turn_col {f : Plane → ℝ} (hf : Continuous f) (x : ℝ) :
    SameSlice (fun y => f (-x,y)) (fun y => turn f (x,y)) strip := by
  apply swap (z:=0) (hf.measurable.comp (measurable_const.prodMk measurable_id)) measurableSet_Icc
  · intro y
    change (-2:ℝ) ≤ 0-y ∧ 0-y ≤ 2 ↔ -2 ≤ y ∧ y ≤ 2
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  intro y _
  rw [zero_sub]
  rfl

end SameSlice

end Sharp
end Grooves
