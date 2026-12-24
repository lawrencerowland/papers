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

-- A 200 m drop can conceal 350 m of cumulative descent.
example (g : ℝ → ℝ) (a : g (-1) = 800) (b : g (-(1/2)) = 600) (c : g 0 = 750)
    (d : g (1/2) = 600) (e : g 1 = 800) (L : ℝ) (h : Within g L) : 350 ≤ L := by
  let τ := fun i : ℕ => (i:ℝ)/2-1
  have ht : Monotone τ := by
    intro i j hij
    unfold τ
    gcongr
  have he := h 4 τ ht (by norm_num [τ]) (by norm_num [τ])
  norm_num [Finset.sum_range_succ,τ,a,b,c,d,e] at he
  exact he

-- A competitor is tested by its height law alone.
example (μ : Measure ℝ) : choices μ =
    {s | ∃ f, LocalTerrain f ∧ Measure.map f ground = μ ∧
      sSup {r | ∃ X Y, Walk X Y ∧ ∀ t ∈ times, r ≤ f (X t,Y t)} = s} :=
  neighbourhood_choices μ

example (μ : Measure ℝ) (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      ∃ A : Finset ℝ, A.card ≤ C*r^(-α) ∧
        ∀ x ∈ choices μ, ∃ a ∈ A, x ∈ Icc a (a+r) :=
  possible_heights.1 μ α hα

-- One law and one simultaneous collection of witnesses for the entire set.
example (S : Set ℝ) (hc : IsCompact S) (hn : S.Nonempty)
    (hi : S ⊆ Ioo (0:ℝ) 800) (hb : UpperBoxZero S) :
    ∃ μ, choices μ = S ∧ ∃ F : S → (ℝ × ℝ) → ℝ,
      (∀ s, Admissible (F s) ∧ Measure.map (F s) ground = μ ∧ bestPass (F s) = s.val ∧
        s.val ∈ floors (F s) ∧ Budgets (F s) s.val) ∧
      ∀ s t, Columns (F s) (F t) ∧ Outlines (F s) (F t) ∧
        ∀ d ∈ Icc (3:ℝ) 4, ∀ h ≤ (800:ℝ),
          Eye.picture (F s) d h = Eye.picture (F t) d h ∧
            ∀ p y, Eye.front (F s) d h p y ↔ Eye.front (F t) d h p y :=
  possible_heights.2 S hc hn hi hb

example : choices (Measure.map (surface false) ground) = {360,710,720} ∧
    surveyed (surface false) = {360,710,720} := exact_three

example : ∃ μ, choices μ = range digitHeight ∧ ¬ (choices μ).Countable ∧
    ∀ a b, Icc a b ⊆ choices μ → b ≤ a := by
  obtain ⟨μ,hr,hu,hn⟩ := uncountable_choices
  exact ⟨μ,hr.1,hu,hn⟩
