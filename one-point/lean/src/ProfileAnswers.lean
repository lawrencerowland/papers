import ProfileMenu
/-! At the two clopen rules, placing a mixed list on either one side forces it to be a singleton. This accounts exactly for the boundary condition at price one. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P}

theorem inside_test (h : coherent a) (w : indexedMenu (catalogue a) u) (q : P) :
    Chorus.found nextBit (u q) (screened (rule₀ ∩ rule₁)) ↔ q ∈ a.inside := by
  rw [menu_any w (first_rules.1.inter first_rules.2).1 proper_rules.2.1]
  constructor
  · rintro ⟨H,d,b⟩
    rcases lookup_list.mp d with rfl|⟨t,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨n,t,rfl⟩|⟨n,_,rfl⟩
    · exact (spare_out (Or.inl (b (mem_range_self 0)).1)).elim
    · exact t
    · exact (side_out (b (mem_range_self 0)).2).elim
    · exact (mixed_out.1 (b (mem_range_self 0)).1).elim
    · exact h.costInside n t
    · exact (mixed_out.1 (b (on_short _ (Nat.zero_le n))).1).elim
  · exact fun t => ⟨_,lookup_list.mpr (Or.inr (Or.inl ⟨t,rfl⟩)),inner_allowed⟩

theorem closed_test (h : coherent a) (w : indexedMenu (catalogue a) u) (q : P) :
    Chorus.found nextBit (u q) (screened (rule₀ ∪ rule₁)) ↔ q ∈ a.closed := by
  rw [menu_any w (first_rules.1.union first_rules.2).1 proper_rules.1]
  constructor
  · rintro ⟨H,d,b⟩
    rcases lookup_list.mp d with rfl|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨n,t,rfl⟩|⟨n,t,rfl⟩
    · exact (spare_out (b (mem_range_self 0))).elim
    · exact h.datesClosed (h.insideDates t)
    · exact h.datesClosed t
    · exact t
    · exact h.edgeClosed n (h.costEdge n t)
    · exact h.edgeClosed n t
  · exact fun t => ⟨_,lookup_list.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,rfl⟩)))),mixed_allowed⟩

theorem either_test (h : coherent a) (w : indexedMenu (catalogue a) u) (q : P) :
    (Chorus.found nextBit (u q) (screened rule₀) ∨
      Chorus.found nextBit (u q) (screened rule₁)) ↔ q ∈ a.dates := by
  rw [menu_any w first_rules.1.1 proper_rules.2.2.1,menu_any w first_rules.2.1 proper_rules.2.2.2]
  constructor
  · intro v
    have e : ∃ H, (q,H) ∈ catalogue a ∧ (range H ⊆ rule₀ ∨ range H ⊆ rule₁) := by
      rcases v with ⟨H,l,d⟩|⟨H,l,d⟩
      · exact ⟨_,l,Or.inl d⟩
      · exact ⟨_,l,Or.inr d⟩
    obtain ⟨H,d,b⟩ := e
    rcases lookup_list.mp d with rfl|⟨t,rfl⟩|⟨t,rfl⟩|⟨_,rfl⟩|⟨n,t,rfl⟩|⟨n,t,rfl⟩
    · exact (spare_out (b.imp (fun f => f (mem_range_self 0)) (fun f => f (mem_range_self 0)))).elim
    · exact h.insideDates t
    · exact t
    · exact b.elim (fun f => (mixed_out.1 (f (mem_range_self 0))).elim)
        (fun f => (mixed_out.2 (f (mem_range_self 1))).elim)
    · exact h.insideDates (h.costInside n t)
    · cases n with
      | zero => exact h.edgeOne t
      | succ n =>
        exact b.elim (fun f => (mixed_out.1 (f (on_short _ (Nat.zero_le _)))).elim)
          (fun f => (mixed_out.2 (f (on_short _ (Nat.succ_pos n)))).elim)
  · exact fun t => Or.inl ⟨_,lookup_list.mpr (Or.inr (Or.inr (Or.inl ⟨t,rfl⟩))),side_allowed⟩

end
end Lens

#print axioms Lens.inside_test
#print axioms Lens.closed_test
#print axioms Lens.either_test
