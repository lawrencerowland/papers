import BranchAnswer
/-! Extra lists never create a short carrier. The fixed patch removed on the common cut misses every inside list needed for a positive answer. -/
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
variable {C : Set (P × Hue × Hue)} {l b : Hue} {V : Hue → Hue → Set X}
variable {K L : Set Tape}


theorem safe_proper (f : D ⊆ rule₀ ∩ rule₁) : D ≠ univ :=
  fun e => proper_rules.2.1 (univ_subset_iff.mp (e ▸ f))

theorem branch_inside (h : secondLaw a R B C) (g : indexedMenu (branchMenu a R B C) u) (q : P)
    (low : safeHeart ⊆ D) (high : D ⊆ rule₀ ∩ rule₁) :
    Chorus.found nextBit (u q) (screened D) ↔ q ∈ a.inside := by
  rw [g.2.1,or_iff_right (safe_proper high)]
  constructor
  · rintro ⟨H,j,v⟩
    have p : range H ⊆ rule₀ := fun _ s => (high (v (subset_closure s))).1
    rcases branch_lookup.mp j with k|⟨z,_,rfl⟩|⟨z,l,_,rfl⟩
    · rcases priced_lookup.mp k with r|⟨i,z,_,rfl⟩
      · rcases lookup_dial.mp r with rfl|⟨t,rfl⟩|⟨_,rfl⟩|⟨n,t,rfl⟩|⟨n,_,rfl⟩|⟨z,_,rfl⟩
        · exact (spare_out (Or.inl (p (mem_range_self _)))).elim
        · exact t
        · exact (mixed_out.1 (p (mem_range_self _))).elim
        · exact (h.first.base.2 0).costInside n t
        · exact (mixed_out.1 (p (on_short _ (Nat.zero_le _)))).elim
        · exact ((dial_separate z).1 (p (mem_range_self _))).elim
      · exact ((dial_separate z).1 (p (on_short _ (Nat.zero_le _)))).elim
    · exact ((branch_separate z _).1 (p (mem_range_self _))).elim
    · exact ((branch_separate z _).1 (p (mem_range_self _))).elim
  · exact fun t => ⟨_,Or.inl (Or.inl (lookup_dial.mpr (Or.inr (Or.inl ⟨t,rfl⟩)))),safe_inner.trans low⟩

theorem branch_outer (h : secondLaw a R B C) (g : indexedMenu (branchMenu a R B C) u) (q : P) :
    Chorus.found nextBit (u q) (screened (rule₀ ∪ rule₁)) ↔ q ∈ a.closed := by
  rw [menu_any g (first_rules.1.union first_rules.2).1 proper_rules.1]
  have v := h.first.base.2 0
  constructor
  · rintro ⟨H,j,b⟩
    rcases branch_lookup.mp j with k|⟨z,l,_⟩|⟨z,w',l,_⟩
    · rcases priced_lookup.mp k with r|⟨i,z,l,_⟩
      · rcases lookup_dial.mp r with rfl|⟨t,_⟩|⟨t,_⟩|⟨n,t,_⟩|⟨n,t,_⟩|⟨z,t,_⟩
        · exact (spare_out (b (mem_range_self 0))).elim
        · exact v.datesClosed (v.insideDates t)
        · exact t
        · exact v.edgeClosed n (v.costEdge n t)
        · exact v.edgeClosed n t
        · exact (h.first.base.2 z).datesClosed (forced_subset h.first t)
      · exact v.edgeClosed _ (h.first.below _ _ _ l)
    · exact (h.first.base.2 z).datesClosed l
    · exact (h.first.base.2 z).datesClosed (h.below _ _ _ l)
  · exact fun t => ⟨_,Or.inl (Or.inl (lookup_dial.mpr
      (Or.inr (Or.inr (Or.inl ⟨t,rfl⟩))))),mixed_allowed⟩

theorem branch_cost (h : secondLaw a R B C) (g : indexedMenu (branchMenu a R B C) u)
    (q : P) (n : ℕ) (low : safeHeart ⊆ D) (high : D ⊆ rule₀ ∩ rule₁) :
    finiteTest nextBit (u q) (screened D) n ↔ q ∈ a.cost n := by
  rw [menu_price g (safe_proper high)]
  constructor
  · rintro ⟨H,j,b,p⟩
    rcases priced_short (branch_short j p) p with ⟨m,l,t,rfl⟩|⟨m,_,_,rfl⟩|⟨m,z,_,_,rfl⟩
    · exact (h.first.base.2 0).costUp l t
    · exact (mixed_out.1 (high (b (on_short _ (Nat.zero_le m)))).1).elim
    · exact ((dial_separate z).1 (high (b (on_short _ (Nat.zero_le _)))).1).elim
  · intro t
    exact ⟨_,Or.inl (Or.inl (lookup_dial.mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,t,rfl⟩)))))),
      (short_in _ n).trans (subset_closure.trans (safe_inner.trans low)),short_cost _ _⟩

theorem branch_edge (h : secondLaw a R B C) (g : indexedMenu (branchMenu a R B C) u)
    (q : P) (n : ℕ) : finiteTest nextBit (u q) (screened (rule₀ ∪ rule₁)) n ↔ q ∈ a.edgeCost n := by
  rw [menu_price g proper_rules.1]
  have v := h.first.base.2 0
  constructor
  · rintro ⟨H,j,_,p⟩
    rcases priced_short (branch_short j p) p with ⟨m,l,t,_⟩|⟨m,l,t,_⟩|⟨m,z,l,t,_⟩
    · exact v.edgeUp l (v.costEdge m t)
    · exact v.edgeUp l t
    · exact v.edgeUp l (h.first.below _ _ _ t)
  · intro t
    exact ⟨_,Or.inl (Or.inl (lookup_dial.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,t,rfl⟩))))))),
      (short_in _ n).trans mixed_allowed,short_cost _ _⟩
end
end Lens

#print axioms Lens.safe_proper
#print axioms Lens.branch_inside
#print axioms Lens.branch_outer
#print axioms Lens.branch_cost
#print axioms Lens.branch_edge
