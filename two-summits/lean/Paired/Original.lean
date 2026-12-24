import Paired.Inverse
/-! §9, exclusion. Return to exactly the 710/360-metre pair of §§4–7.
Every possible pass for its law is a knot height of the shallow member. -/
noncomputable section
open Set MeasureTheory TwoSummits
namespace Paired.Third
open Sard

def original (deep : Bool) : Plane → ℝ := Function.uncurry (height deep)
def lawA := Measure.map (original false) ground
def heights : Set ℝ := {360,710,720}

def model (deep : Bool) : Crest where
  R := row deep
  p := spine
  k := 1/80
  b := 0
  q := 1
  smoothR := row_smooth deep
  smoothP := spine_smooth
  curvature := by norm_num
  centre := by norm_num
  rear := by norm_num
  near0 := start_zero deep
  far0 := finish_zero deep
  near800 := first_top deep
  far800 := second_top deep
  p0 := left_spine
  p1 := right_spine
  rangeP := fun _ hy => spine_range hy
  base := by rw [pass_level];exact pass_pos deep
  rise₁ := first_ascent deep
  fall₁ := descent deep
  rise₂ := ascent deep
  fall₂ := last_descent deep

theorem filled_eq (x p h : ℝ) : filled (1/80) p h x = colHeight x p h := by
  unfold filled colHeight
  ring

theorem original_eq (d : Bool) : original d = (model d).hill := by
  funext z
  exact (filled_eq z.1 _ _).symm

theorem original_ok (d : Bool) : Admissible (original d) := by
  rw [original_eq]
  exact (model d).admissible ((model d).fixed rfl)

theorem original_pass (d : Bool) : bestPass (original d) = saddle d :=
  greatest_pass (best_floor d)

theorem original_budget (d : Bool) : Budgets (original d) (saddle d) := least_descent d

theorem original_columns (d : Bool) : Columns (original d) (original false) := by
  cases d
  · exact fun _ _ _ _ => rfl
  exact fun x _ s hs => (conditional_law x s hs).symm

theorem original_law (d : Bool) : Measure.map (original d) ground = lawA :=
  (original_columns d).law (smooth d).continuous (smooth false).continuous

theorem reference_knots {y : ℝ} (hy : y ∈ Ioo (-2:ℝ) 2)
    (hd : deriv (row false) y = 0) (hh : row false y < 800) :
    row false y ∈ heights := by
  rcases lt_trichotomy y (-1) with h|h|h0
  · exact (segment_speed (part_near false) (by norm_num) ⟨hy.1,h⟩ hd).elim
  · rw [h,end_at (part_near false) (by norm_num)] at hh
    exact (lt_irrefl _ hh).elim
  rcases lt_trichotomy y (-1/4) with h|h|h1
  · exact (segment_speed (part_down false) (by norm_num) ⟨h0,h⟩ hd).elim
  · rw [h,end_at (part_down false) (by norm_num)]
    norm_num [heights]
  rcases lt_trichotomy y (0) with h|h|h2
  · exact (segment_speed part_A₁ (by norm_num) ⟨h1,h⟩ hd).elim
  · rw [h,end_at part_A₁ (by norm_num)]
    norm_num [heights]
  rcases lt_trichotomy y (1/4) with h|h|h3
  · exact (segment_speed part_A₂ (by norm_num) ⟨h2,h⟩ hd).elim
  · rw [h,end_at part_A₂ (by norm_num)]
    norm_num [heights]
  rcases lt_trichotomy y (1) with h|h|h4
  · exact (segment_speed (part_up false) (by norm_num) ⟨h3,h⟩ hd).elim
  · rw [h,end_at (part_up false) (by norm_num)] at hh
    exact (lt_irrefl _ hh).elim
  rcases lt_trichotomy y (5/4) with h|h|h5
  · exact (segment_speed (part_back false) (by norm_num) ⟨h4,h⟩ hd).elim
  · rw [h,end_at (part_back false) (by norm_num)]
    norm_num [heights]
  rcases lt_trichotomy y (11/8) with h|h|h6
  · exact (segment_speed part_A₃ (by norm_num) ⟨h5,h⟩ hd).elim
  · rw [h,end_at part_A₃ (by norm_num)]
    norm_num [heights]
  rcases lt_trichotomy y (15/8) with h|h|h7
  · exact (segment_speed part_A₄ (by norm_num) ⟨h6,h⟩ hd).elim
  · rw [h,end_at part_A₄ (by norm_num)]
    norm_num [heights]
  exact (segment_speed (part_tail false) (by norm_num) ⟨h7,hy.2⟩ hd).elim

theorem upper : choices lawA ⊆ heights := by
  intro z hz
  have ht := (choices_inside _ hz).2
  obtain ⟨⟨x,y⟩,hi,he,hd⟩ := reference_critical (original_ok false) hz
  rw [original_eq] at he hd
  obtain ⟨h₁,h₂⟩ := (model false).critical_row hi hd
  have hy : row false y = z := h₁.symm.trans he
  exact hy ▸ reference_knots hi.2 h₂ (hy.trans_lt ht)

end Paired.Third
