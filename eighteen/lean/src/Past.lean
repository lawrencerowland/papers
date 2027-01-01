import Extension
import Mathlib.MeasureTheory.Measure.Trim

/-! The information available up to and including a specified
site. The generators can begin arbitrarily far back. -/
namespace Eighteen
open Classical
noncomputable section
namespace Line
open Set Filter MeasureTheory
open MeasurableSpace

def past (i : ℤ) := generateFrom (range (cyl i))

def boundedAbove : Set (Set World) := {E | ∃ i, MeasurableSet[past i] E}

variable {p : Mass} {w v : Word} {n m : ℕ} {x : World} {a b : Toss} {i j : ℤ}
variable {μ ν : Measure World} {E : Set World}

theorem nil_cell (i : ℤ) : cyl i [] = univ := by ext; simp [cyl,page]

theorem shorter (e : x ∈ cyl i w) (f : x ∈ cyl i v) (l : w.length ≤ v.length) :
    cyl i v ⊆ cyl i w := by
  induction w generalizing i v with
  | nil => rw [nil_cell]; exact subset_univ _
  | cons a w ih =>
    rcases v with _|⟨b,v⟩
    · simp at l
    rw [cell_new] at e f
    intro y h
    rw [cell_new] at h ⊢
    exact ⟨h.1.trans (f.1.symm.trans e.1),ih e.2 f.2 (Nat.le_of_succ_le_succ l) h.2⟩

theorem prefix_pi (i : ℤ) : IsPiSystem (range (cyl i)) := by
  rintro _ ⟨w,rfl⟩ _ ⟨v,rfl⟩ ⟨x,e,f⟩
  rcases le_total w.length v.length with a|a
  · exact ⟨v,(inter_eq_self_of_subset_right (shorter e f a)).symm⟩
  · exact ⟨w,(inter_eq_self_of_subset_left (shorter f e a)).symm⟩

theorem in_past (i : ℤ) (w : Word) : MeasurableSet[past i] (cyl i w) :=
  measurableSet_generateFrom ⟨w,rfl⟩

theorem past_le (i : ℤ) : past i ≤ (inferInstance : MeasurableSpace World) := by
  apply generateFrom_le
  rintro _ ⟨w,rfl⟩
  exact (clopen _ _).2.measurableSet

theorem next_past (i : ℤ) : past i ≤ past (i+1) := by
  apply generateFrom_le
  rintro _ ⟨w,rfl⟩
  have e : cyl i w = ⋃ a, cyl (i+1) (a::w) := by ext; simp
  rw [e];exact MeasurableSet.iUnion (fun _ => in_past _ _)

theorem past_increases (h : i ≤ j) : past i ≤ past j := by
  obtain ⟨n,u⟩ := Int.le.dest h
  subst j
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact ih.trans (next_past _)

theorem bounded_pi : IsPiSystem boundedAbove := by
  rintro E ⟨i,h⟩ F ⟨j,l⟩ _
  have e : MeasurableSet[past (max i j)] E := past_increases (le_max_left ..) _ h
  have f : MeasurableSet[past (max i j)] F := past_increases (le_max_right ..) _ l
  exact ⟨_,e.inter f⟩

theorem full : (inferInstance : MeasurableSpace World) = generateFrom boundedAbove := by
  apply le_antisymm
  · have h : @Measurable World World (generateFrom boundedAbove) _ id := by
      refine (@measurable_pi_iff World ℤ (fun _ => Toss) (generateFrom boundedAbove) _ id).mpr ?_
      intro i S _
      rw [← biUnion_preimage_singleton]
      apply MeasurableSet.biUnion (to_countable S)
      intro a _
      apply measurableSet_generateFrom
      refine ⟨i,?_⟩
      rw [show (fun x : World => id x i) ⁻¹' {a} = cyl i [a] by ext;simp [nil_cell]]
      exact in_past _ _
    have f := measurable_iff_comap_le.mp h
    rwa [MeasurableSpace.comap_id] at f
  · apply generateFrom_le
    rintro E ⟨i,h⟩
    exact past_le i E h

end Line
end
end Eighteen
