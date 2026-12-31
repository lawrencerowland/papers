import DialCosts
/-! Permit a finite mixed list with the dial written into its colours, only at the budgets allowed by the new column. The first budget is already fixed. -/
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

def pricedDials (a : Profile P) (R : Set (P × Hue)) (B : ℕ → Set (P × Hue)) :=
  dialCatalogue a R ∪ ⋃ n : ℕ,
    (fun p : P × Hue => (p.1,shortList (dialList p.2) (n+1))) '' B (n+1)

theorem short_continuous (n : ℕ) : Continuous (fun z => shortList (dialList z) n) := by
  refine continuous_pi fun i => ?_
  exact (continuous_apply (cycleIndex n i).val).comp dial_list_cont

theorem priced_dial_analytic [PolishSpace P] (h : dialCostLaw a R B) :
    AnalyticSet (pricedDials a R B) :=
  analytic_union (dial_analytic h.base) (AnalyticSet.iUnion fun n =>
    (h.analytic (n+1)).image_of_continuous
      (continuous_fst.prod_mk ((short_continuous (n+1)).comp continuous_snd)))

theorem priced_lookup : (q,H) ∈ pricedDials a R B ↔ (q,H) ∈ dialCatalogue a R ∨
    ∃ n z, (q,z) ∈ B (n+1) ∧ H = shortList (dialList z) (n+1) := by
  constructor
  · rintro (h|h)
    · exact Or.inl h
    obtain ⟨n,⟨q',z⟩,v,e⟩ := mem_iUnion.mp h
    have s : q' = q := congrArg Prod.fst e
    subst q'
    exact Or.inr ⟨n,z,v,(congrArg Prod.snd e).symm⟩
  rintro (h|⟨n,z,u,rfl⟩)
  · exact Or.inl h
  exact Or.inr (mem_iUnion.mpr ⟨n,(q,z),u,rfl⟩)

def fitsDial (H : Album) (z : Hue) :=
  range H ⊆ rule₀ ∨ range H ⊆ rule₁ ∨ range H ⊆ allowance z

theorem picked_dial (v : fitsDial (shortList (dialList y) (n+1)) z) : y = z := by
  rcases v with b|b|b
  · exact ((dial_separate y).1 (b (on_short _ (Nat.zero_le _)))).elim
  · exact ((dial_separate y).2 (b (on_short _ (Nat.succ_pos _)))).elim
  have t := (b (on_short _ (Nat.zero_le _))).resolve_left (fun u => (dial_separate y).1 u.1)
  exact (code_written y _).symm.trans t.2.2

theorem priced_short (d : (q,H) ∈ pricedDials a R B) (p : affordable n H) :
    (∃ m ≤ n, q ∈ a.cost m ∧ H = shortList innerList m) ∨
    (∃ m ≤ n, q ∈ a.edgeCost m ∧ H = shortList mixedList m) ∨
      ∃ k z, k+1 ≤ n ∧ (q,z) ∈ B (k+1) ∧ H = shortList (dialList z) (k+1) := by
  rcases priced_lookup.mp d with a|⟨k,z,b,rfl⟩
  · rcases dial_short_only a p with l|l
    · exact Or.inl l
    · exact Or.inr (Or.inl l)
  exact Or.inr (Or.inr ⟨k,z,price_lower (dial_list_inj z) p,b,rfl⟩)
end
end Lens

#print axioms Lens.short_continuous
#print axioms Lens.priced_dial_analytic
#print axioms Lens.priced_lookup
#print axioms Lens.picked_dial
#print axioms Lens.priced_short
