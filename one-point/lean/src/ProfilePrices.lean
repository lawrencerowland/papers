import ProfileAnswers
/-! Distinct tails charge exactly the requested number of points inside and in the closure, even if cheaper permissions overlap. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P}

theorem short_only (d : (q,H) ∈ catalogue a) (p : affordable n H) :
    (∃ m ≤ n, q ∈ a.cost m ∧ H = shortList innerList m) ∨
    ∃ m ≤ n, q ∈ a.edgeCost m ∧ H = shortList mixedList m := by
  rcases lookup_list.mp d with rfl|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨m,t,rfl⟩|⟨m,t,rfl⟩
  · exact (never_affordable (distinct_ribbons _ _) n p).elim
  · exact (never_affordable (distinct_ribbons _ _) n p).elim
  · exact (never_affordable (distinct_ribbons _ _) n p).elim
  · exact (never_affordable (distinct_ribbons _ _) n p).elim
  · exact Or.inl ⟨_,price_lower (distinct_ribbons _ _) p,t,rfl⟩
  · exact Or.inr ⟨_,price_lower (distinct_ribbons _ _) p,t,rfl⟩

theorem price_inside (h : coherent a) (w : indexedMenu (catalogue a) u) (q : P) (n : ℕ) :
    finiteTest nextBit (u q) (screened (rule₀ ∩ rule₁)) n ↔ q ∈ a.cost n := by
  rw [menu_price w proper_rules.2.1]
  constructor
  · rintro ⟨H,d,b,p⟩
    rcases short_only d p with ⟨m,l,t,rfl⟩|⟨m,_,_,rfl⟩
    · exact h.costUp l t
    · exact (mixed_out.1 (b (on_short _ (Nat.zero_le m))).1).elim
  · intro t
    exact ⟨_,lookup_list.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,t,rfl⟩))))),
      (short_in _ n).trans inner_allowed,short_cost _ _⟩

theorem price_closed (h : coherent a) (w : indexedMenu (catalogue a) u) (q : P) (n : ℕ) :
    finiteTest nextBit (u q) (screened (rule₀ ∪ rule₁)) n ↔ q ∈ a.edgeCost n := by
  rw [menu_price w proper_rules.1]
  constructor
  · rintro ⟨H,d,_,p⟩
    rcases short_only d p with ⟨m,l,t,rfl⟩|⟨m,l,t,rfl⟩
    · exact h.edgeUp l (h.costEdge m t)
    · exact h.edgeUp l t
  · intro t
    exact ⟨_,lookup_list.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n,t,rfl⟩))))),
      (short_in _ n).trans mixed_allowed,short_cost _ _⟩

theorem reads_profile {r : ℕ → ℕ} {I : Dates} (v : alternating r I) (h : coherent a)
    (w : indexedMenu (catalogue a) u) :
    showsProfile nextBit (switchLamp r I rule₀ rule₁) u a := by
  have t (q) := three_tests v first_rules.1 first_rules.2 (w.1 q)
  exact ⟨fun q => (t q).1.1.trans (inside_test h w q),
    fun q => (t q).2.1.trans (either_test h w q),
    fun q => (t q).2.2.1.trans (closed_test h w q),
    fun q n => ((t q).1.2.1 n).trans (price_inside h w q n),
    fun q n => ((t q).2.2.2.1 n).trans (price_closed h w q n)⟩

theorem realise_profile [PolishSpace P] {r : ℕ → ℕ} {I : Dates} (c : alternating r I)
    (v : Continuous j) (w : Injective j) (h : coherent a) :
    ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, completeStart (u q)) ∧
      showsProfile nextBit (switchLamp r I rule₀ rule₁) u a := by
  obtain ⟨u,b,i,m⟩ := programme_menu v w (catalogue_analytic h) (catalogue_total _)
  exact ⟨u,b,i,m.1,reads_profile c h m⟩

end
end Lens

#print axioms Lens.short_only
#print axioms Lens.price_inside
#print axioms Lens.price_closed
#print axioms Lens.reads_profile
#print axioms Lens.realise_profile
