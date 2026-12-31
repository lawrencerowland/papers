import OneDayTable
/-! A continuous display that is consulted only on a closed part of the lamp. Checking the limit points of a dense list cannot be replaced by checking the listed points alone. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X Y : Type} [TopologicalSpace P] [MetricSpace X] [MetricSpace Y] {A L : Set Y}
variable {n m i : ℕ} {y : ℕ → X} {z : ℕ → Y} {c : Y → X} {T : Y → Y} {v : P → Y}
variable {S : Set (P × (ℕ → X))} {F : ℕ → Set (P × (ℕ → X))}

def consulted (L A : Set Y) (c : Y → X) (D : Set X) :=
  L ∩ (Aᶜ ∪ c ⁻¹' D)

theorem restricted_list (l : IsClosed L) (a : IsCompact A) (d : Continuous c) :
    spread z ⊆ consulted L A c (spread y) ↔
      (∀ i, z i ∈ L) ∧ ∀ n : ℕ, ∃ m : ℕ, ∀ i, z i ∈ thickening (1/((m:ℝ)+1)) A →
        nearList n y (c (z i)) := by
  constructor
  · intro w
    refine ⟨fun i => (w (subset_closure (mem_range_self i))).1,fun n => ?_⟩
    let V := (spread z)ᶜ ∪ c ⁻¹' thickening (1/((n:ℝ)+1)) (spread y)
    have o : IsOpen V := isClosed_closure.isOpen_compl.union
      (isOpen_thickening.preimage d)
    have h : A ⊆ V := by
      intro x b
      by_cases g : x ∈ spread z
      · right
        exact self_subset_thickening (by positivity : (0:ℝ) < 1/((n:ℝ)+1)) _
          ((w g).2.resolve_left (fun t => t b))
      · exact Or.inl g
    obtain ⟨δ,e,j⟩ := a.exists_cthickening_subset_open o h
    obtain ⟨m,g⟩ := exists_nat_one_div_lt e
    refine ⟨m,fun i b => list_near.mpr ?_⟩
    have r := j (cthickening_mono g.le _ (thickening_subset_cthickening _ _ b))
    exact r.resolve_left (fun t => t (subset_closure (mem_range_self _)))
  · rintro ⟨h,w⟩ x e
    refine ⟨closure_minimal (range_subset_iff.mpr h) l e,or_iff_not_imp_left.mpr fun b => ?_⟩
    have v : x ∈ A := by_contra b
    apply isClosed_closure.closure_subset
    apply Metric.mem_closure_iff.mpr
    intro δ p
    obtain ⟨n,u⟩ := exists_nat_one_div_lt p
    obtain ⟨m,t⟩ := w n
    have r : spread z ⊆ (thickening (1/((m:ℝ)+1)) A)ᶜ ∪
        c ⁻¹' cthickening (1/((n:ℝ)+1)) (spread y) := by
      refine closure_minimal (range_subset_iff.mpr fun i => ?_)
        (isOpen_thickening.isClosed_compl.union (isClosed_cthickening.preimage d))
      exact or_iff_not_imp_left.mpr fun q => thickening_subset_cthickening _ _
        (list_near.mp (t _ (by_contra q)))
    have j : c x ∈ cthickening (1/((n:ℝ)+1)) (spread y) :=
      (r e).resolve_left fun l => l (self_subset_thickening (by positivity) _ v)
    exact mem_thickening_iff.mp (cthickening_subset_thickening' p u _ j)
end
end Lens

#print axioms Lens.restricted_list
