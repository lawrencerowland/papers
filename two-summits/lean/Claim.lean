import Paired
open Set MeasureTheory TwoSummits Paired

example (d : Bool) {x y : ℝ} (hx : x ∈ strip) (hy : y ∈ strip) :
    (height d x y = 800 ↔ (x = -1 ∧ y = -1) ∨ (x = 1 ∧ y = 1)) ∧
    (IsLocalMaxOn (surface d) (strip ×ˢ strip) (x,y) ↔
      (x = -1 ∧ y = -1) ∨ (x = 1 ∧ y = 1)) ∧
    IsGreatest (height d x '' strip) (profile x) :=
  ⟨Paired.highest d hx hy, Paired.only_two d hx hy, Paired.skyline d hx⟩

example : Measure.map (surface false) ground = Measure.map (surface true) ground :=
  height_law

-- Include every downhill stretch in every finite partition of the walk.
example (g : ℝ → ℝ) (L : ℝ) : Within g L ↔
    ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → t 0 = -1 → t n = 1 →
      ∑ i ∈ Finset.range n, max (g (t i) - g (t (i+1))) 0 ≤ L := Iff.rfl

example (L : ℝ) :
    ((∃ X Y, Walk X Y ∧ Within (fun t => height false (X t) (Y t)) L) ↔ 90 ≤ L) ∧
    ((∃ X Y, Walk X Y ∧ Within (fun t => height true (X t) (Y t)) L) ↔ 440 ≤ L) :=
  exact_budgets L
