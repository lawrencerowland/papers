import BranchPrices
/-! One family of open questions realises all prescribed columns at once, including a separate arbitrary compact entry relation. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable (key₀ : Word)
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P} {B : ℕ → Set (P × Hue)}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}
variable {X : Type} [TopologicalSpace X] {T : X → X} {f : P → X} {O : Hue → Set X}
variable {w : P → Tape}
variable {C : Set (P × Hue × Hue)} {l b : Hue} {V : Hue → Hue → Set X}
variable {K L : Set Tape}


theorem branch_entries (d : largeSteps r) (h : secondLaw a R B C)
    (v : indexedMenu (pricedDials a (unavoidable a B) B) w)
    (g : indexedMenu (branchMenu a R B C) u) (n : ℕ) (q : P) (z l : Hue) [PolishSpace P] :
    entryCost nextBit (u q) (secondTarget key₀ r z l) n ↔ (q,z) ∈ B n := by
  rw [second_finite key₀ d,← dial_entry_answer d (forced_law h.first) v n q z,dialTarget,
    three_prices d first_rules.1 first_rules.2 (allowance_in z) (allowance_closed z)
      (allowance_out z) (g.1 q).1.1,
    three_prices d first_rules.1 first_rules.2 (allowance_in z) (allowance_closed z)
      (allowance_out z) (v.1 q).1.1,fits_finite g,fits_finite v]
  exact ⟨fun ⟨H,j,a,b⟩ => ⟨H,branch_short j a,a,b⟩,fun ⟨H,j,a,b⟩ => ⟨H,Or.inl j,a,b⟩⟩

theorem second_profile (d : largeSteps r) (h : secondLaw a R B C)
    (f : admitsBase a B) (g : indexedMenu (branchMenu a R B C) u)
    (s : ∀ q, dialReady (u q)) (z l : Hue) :
    showsProfile nextBit (secondTarget key₀ r z l) u (atDial a R z) := by
  have i (q) := board_aligned (g.1 q).1.1
  have k : safeHeart ⊆ rule₀ ∩ rule₁ := fun _ p => p.1
  obtain ⟨lo,hi⟩ := second_bounds key₀ r z l
  have j (q) := (window_marks d first_rules.1 first_rules.2 (allowance z)
    (board_aligned (g.1 q).1.1)).2
  refine ⟨fun q => ⟨fun b => (branch_inside h g q k Subset.rfl).mp (trim_found (i q) hi b),
    fun b => trim_found (i q) lo ((branch_inside h g q Subset.rfl k).mpr b)⟩,
    fun q => branch_date key₀ d h f g s q _ _,?_,
    fun q n => ⟨fun b => (branch_cost h g q n k Subset.rfl).mp (trim_finite (i q) hi b),
      fun b => trim_finite (i q) lo ((branch_cost h g q n Subset.rfl k).mpr b)⟩,?_⟩
  · intro q
    rw [same_outer key₀]
    exact (j q).1.trans (branch_outer h g q)
  · intro q n
    rw [same_outer key₀]
    exact ((j q).2.1 n).trans (branch_edge h g q n)

theorem before_survey [PolishSpace P] (d : largeSteps r) (v : Continuous j)
    (e : Injective j) (h : secondLaw a R B C) :
    ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
      ∀ key₀ : Word, showsSecond nextBit (secondTarget key₀ r) u a R B C := by
  have b := forced_law h.first
  obtain ⟨w,_,_,f,_⟩ := programme_dial v e (dial_analytic b.base) (dial_total _ _)
  have p (q) : ∃ H, (q,H) ∈ pricedDials a (unavoidable a B) B := by
    obtain ⟨H,k⟩ := dial_total a (unavoidable a B) q
    exact ⟨_,Or.inl k⟩
  obtain ⟨w',_,_,l,_⟩ := programme_dial v e (priced_dial_analytic b) p
  have n (q) : ∃ H, (q,H) ∈ branchMenu a R B C := by
    obtain ⟨H,k⟩ := p q
    exact ⟨_,Or.inl k⟩
  obtain ⟨u,i,s,g,t⟩ := programme_dial v e (branch_analytic h) n
  have y := base_deduction b f l
  exact ⟨u,i,s,fun q => (g.1 q).1.1,fun key₀ => ⟨fun k =>
    ⟨fun z => second_profile key₀ d h y g t z k,fun n q z => branch_entries key₀ d h l g n q z k⟩,
    branch_answer key₀ d h y g⟩⟩

theorem programme_second [PolishSpace P] (d : largeSteps r) (v : Continuous j)
    (e : Injective j) (h : secondLaw a R B C) :
    ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
      showsSecond nextBit (secondTarget key₀ r) u a R B C := by
  obtain ⟨u,a,b,l,f⟩ := before_survey d v e h
  exact ⟨u,a,b,l,f key₀⟩
end
end Lens

#print axioms Lens.branch_entries
#print axioms Lens.second_profile
#print axioms Lens.before_survey
#print axioms Lens.programme_second
