import DialEntryAnswer
/-! Complete joint classification of ordinary, entry and closure prices and dates, with the same evidence at every dial value. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P} {B : ℕ → Set (P × Hue)}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}
variable {X : Type} [TopologicalSpace X] {T : X → X} {f : P → X} {O : Hue → Set X}
variable {w : P → Tape}

theorem priced_profile (d : largeSteps r) (b : dialCostLaw a R B)
    (h : indexedMenu (dialCatalogue a R) w) (g : indexedMenu (pricedDials a R B) u)
    (s : ∀ q, dialReady (u q)) (z : Hue) :
    showsProfile nextBit (dialTarget r z) u (atDial a R z) := by
  have t (q) := window_marks d first_rules.1 first_rules.2 (allowance z) (board_aligned (g.1 q).1.1)
  refine ⟨fun q => (t q).1.1.trans ?_,fun q =>
    (dial_criterion d first_rules.1 first_rules.2 (allowance_closed z) (allowance_in z)
      (allowance_out z) (s q)).trans (same_date_answer b h g q z),
    fun q => (t q).2.1.trans ?_,fun q n => ((t q).1.2.1 n).trans ?_,
    fun q n => ((t q).2.2.1 n).trans ?_⟩
  · exact added_any h g (first_rules.1.inter first_rules.2).1 proper_rules.2.1
      (dial_inner b.base h q) fun _ y _ k =>
        ((dial_separate y).1 (k (on_short _ (Nat.zero_le _))).1).elim
  · exact added_any h g (first_rules.1.union first_rules.2).1 proper_rules.1
      (dial_outer b.base h q) fun i y p _ =>
        (b.base.2 y).edgeClosed (i+1) (b.below _ _ _ p)
  · exact added_finite h g proper_rules.2.1 (dial_cost b.base h q n) fun _ y _ _ k =>
      ((dial_separate y).1 (k (on_short _ (Nat.zero_le _))).1).elim
  · exact added_finite h g proper_rules.1 (dial_edge_cost b.base h q n) fun _ y l p _ =>
      (b.base.2 y).edgeUp l (b.below _ _ _ p)

theorem programme_costs [PolishSpace P] (d : largeSteps r) (v : Continuous j)
    (e : Injective j) (b : dialCostLaw a R B) :
    ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
      showsDialCosts nextBit (dialTarget r) u a R B := by
  obtain ⟨w,_,_,h,_⟩ := programme_dial v e (dial_analytic b.base) (dial_total _ _)
  have p (q) : ∃ H, (q,H) ∈ pricedDials a R B := by
    obtain ⟨H,k⟩ := dial_total a R q
    exact ⟨_,Or.inl k⟩
  obtain ⟨u,l,k,g,s⟩ := programme_dial v e (priced_dial_analytic b) p
  exact ⟨u,l,k,fun q => (g.1 q).1.1,priced_profile d b h g s,dial_entry_answer d b g⟩

def allPricesAtDial (O : Hue → Set Tape) :=
  ∀ {P : Type} [TopologicalSpace P] [PolishSpace P] {j : P → Baire},
    Continuous j → Injective j → ∀ (a : Profile P) (R : Set (P × Hue)) (B : ℕ → Set (P × Hue)),
      dialCostLaw a R B ↔ ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
        showsDialCosts nextBit O u a R B

theorem exact_dial_prices (d : largeSteps r) : allPricesAtDial (dialTarget r) := by
  intro P _ _ j v w a R B
  refine ⟨programme_costs d v w,?_⟩
  rintro ⟨u,c,_,_,s⟩
  haveI : PolishSpace Tape := tape_polish
  exact required_costs continuous_next tape_minimal c (dial_open r) s

theorem full_dial :
    ∃ O : Hue → Set Tape, sameEvidence O ∧ allDials O ∧ allPricesAtDial O := by
  obtain ⟨r,g⟩ := wide_clock
  exact ⟨_,same_dial g,exact_dial g,exact_dial_prices g⟩
end
end Lens

#print axioms Lens.priced_profile
#print axioms Lens.programme_costs
#print axioms Lens.exact_dial_prices
#print axioms Lens.full_dial
