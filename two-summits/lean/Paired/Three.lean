import Paired.Superlevel
/-! Exactly three answers to the particular survey in the paper.
There is no assertion here that the third terrain shares the depth cameras. -/
noncomputable section
open Set MeasureTheory TwoSummits
namespace Paired
open Sard

def surveyed (g : Plane → ℝ) :=
  {s | ∃ f, Admissible f ∧ Measure.map f ground = Measure.map g ground ∧
    Columns f g ∧ Outlines f g ∧ bestPass f = s ∧ Budgets f s}

namespace Third
theorem original_mem (d : Bool) : saddle d ∈ surveyed (original false) :=
  ⟨original d,original_ok d,original_law d,original_columns d,
    (original_columns d).outlines (original_ok d) (original_ok false),original_pass d,
    original_budget d⟩

theorem third_mem : (720:ℝ) ∈ surveyed (original false) :=
  ⟨third,third_ok,third_law,third_columns,third_columns.outlines third_ok (original_ok false),
    third_pass,third_budget⟩

theorem lower : heights ⊆ surveyed (original false) := by
  intro s hs
  simp only [heights,mem_insert_iff,mem_singleton_iff] at hs
  rcases hs with rfl|rfl|rfl
  · exact original_mem true
  · exact original_mem false
  exact third_mem

theorem between : surveyed (original false) ⊆ choices lawA := by
  rintro s ⟨f,h,hl,_,_,he,_⟩
  exact ⟨f,h,hl,he⟩

end Third

theorem exact_three :
    choices Third.lawA = {360,710,720} ∧
    surveyed (Third.original false) = {360,710,720} :=
  ⟨Subset.antisymm Third.upper (Third.lower.trans Third.between),
    Subset.antisymm (Third.between.trans Third.upper) Third.lower⟩

end Paired
