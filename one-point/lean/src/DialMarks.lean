import DialCatalogue
/-! The dial lists are infinite and straddle the two rules. They affect neither finite price and impose no additional mark successes. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}

theorem dial_inner (h : dialLaw a R) (w : indexedMenu (dialCatalogue a R) u) (q : P) :
    Chorus.found nextBit (u q) (screened (rule₀ ∩ rule₁)) ↔ q ∈ a.inside := by
  rw [menu_any w (first_rules.1.inter first_rules.2).1 proper_rules.2.1]
  constructor
  · rintro ⟨H,d,b⟩
    rcases lookup_dial.mp d with rfl|⟨t,rfl⟩|⟨_,rfl⟩|⟨n,t,rfl⟩|⟨n,_,rfl⟩|⟨z,_,rfl⟩
    · exact (spare_out (Or.inl (b (mem_range_self 0)).1)).elim
    · exact t
    · exact (mixed_out.1 (b (mem_range_self 0)).1).elim
    · exact (h.2 0).costInside n t
    · exact (mixed_out.1 (b (on_short _ (Nat.zero_le n))).1).elim
    · exact ((dial_separate z).1 (b (mem_range_self 0)).1).elim
  · exact fun t => ⟨_,lookup_dial.mpr (Or.inr (Or.inl ⟨t,rfl⟩)),inner_allowed⟩

theorem dial_outer (h : dialLaw a R) (w : indexedMenu (dialCatalogue a R) u) (q : P) :
    Chorus.found nextBit (u q) (screened (rule₀ ∪ rule₁)) ↔ q ∈ a.closed := by
  rw [menu_any w (first_rules.1.union first_rules.2).1 proper_rules.1]
  have v := h.2 0
  constructor
  · rintro ⟨H,d,b⟩
    rcases lookup_dial.mp d with rfl|⟨t,rfl⟩|⟨t,rfl⟩|⟨n,t,rfl⟩|⟨n,t,rfl⟩|⟨z,t,rfl⟩
    · exact (spare_out (b (mem_range_self 0))).elim
    · exact v.datesClosed (v.insideDates t)
    · exact t
    · exact v.edgeClosed n (v.costEdge n t)
    · exact v.edgeClosed n t
    · exact (h.2 z).datesClosed t
  · exact fun t => ⟨_,lookup_dial.mpr (Or.inr (Or.inr (Or.inl ⟨t,rfl⟩))),mixed_allowed⟩

theorem dial_short_only (d : (q,H) ∈ dialCatalogue a R) (p : affordable n H) :
    (∃ m ≤ n, q ∈ a.cost m ∧ H = shortList innerList m) ∨
    ∃ m ≤ n, q ∈ a.edgeCost m ∧ H = shortList mixedList m := by
  rcases d with h|⟨⟨y,z⟩,_,l⟩
  · exact short_only (a:={a with dates := ∅}) h p
  have e : dialList z = H := congrArg Prod.snd l
  exact (never_affordable (dial_list_inj z) n (e.symm ▸ p)).elim

theorem dial_cost (h : dialLaw a R) (w : indexedMenu (dialCatalogue a R) u) (q : P) (n : ℕ) :
    finiteTest nextBit (u q) (screened (rule₀ ∩ rule₁)) n ↔ q ∈ a.cost n := by
  rw [menu_price w proper_rules.2.1]
  constructor
  · rintro ⟨H,d,b,p⟩
    rcases dial_short_only d p with ⟨m,l,t,rfl⟩|⟨m,_,_,rfl⟩
    · exact (h.2 0).costUp l t
    · exact (mixed_out.1 (b (on_short _ (Nat.zero_le m))).1).elim
  · intro t
    exact ⟨_,lookup_dial.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,t,rfl⟩)))),
      (short_in _ n).trans inner_allowed,short_cost _ _⟩

theorem dial_edge_cost (h : dialLaw a R) (w : indexedMenu (dialCatalogue a R) u) (q : P) (n : ℕ) :
    finiteTest nextBit (u q) (screened (rule₀ ∪ rule₁)) n ↔ q ∈ a.edgeCost n := by
  rw [menu_price w proper_rules.1]
  have v := h.2 0
  constructor
  · rintro ⟨H,d,_,p⟩
    rcases dial_short_only d p with ⟨m,l,t,rfl⟩|⟨m,l,t,rfl⟩
    · exact v.edgeUp l (v.costEdge m t)
    · exact v.edgeUp l t
  · intro t
    exact ⟨_,lookup_dial.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,t,rfl⟩))))),
      (short_in _ n).trans mixed_allowed,short_cost _ _⟩

end
end Lens

#print axioms Lens.dial_inner
#print axioms Lens.dial_outer
#print axioms Lens.dial_short_only
#print axioms Lens.dial_cost
#print axioms Lens.dial_edge_cost
