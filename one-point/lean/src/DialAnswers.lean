import DialMarks
/-! The two fixed sides can only force dates already required by the hypotheses. The third rule admits precisely the prescribed extra answers. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}

theorem dial_answer (h : dialLaw a R) (w : indexedMenu (dialCatalogue a R) u) (q : P) (z : Hue) :
    (Chorus.found nextBit (u q) (screened rule₀) ∨ Chorus.found nextBit (u q) (screened rule₁) ∨
      Chorus.found nextBit (u q) (screened (allowance z))) ↔ (q,z) ∈ R := by
  rw [menu_any w first_rules.1.1 proper_rules.2.2.1,menu_any w first_rules.2.1 proper_rules.2.2.2,
    menu_any w (allowance_closed z) (allowance_proper z)]
  have g := h.2 z
  constructor
  · intro v
    have e : ∃ H, (q,H) ∈ dialCatalogue a R ∧
        (range H ⊆ rule₀ ∨ range H ⊆ rule₁ ∨ range H ⊆ allowance z) := by
      rcases v with ⟨H,l,d⟩|⟨H,l,d⟩|⟨H,l,d⟩
      · exact ⟨_,l,Or.inl d⟩
      · exact ⟨_,l,Or.inr (Or.inl d)⟩
      · exact ⟨_,l,Or.inr (Or.inr d)⟩
    obtain ⟨H,d,b⟩ := e
    rcases lookup_dial.mp d with rfl|⟨t,rfl⟩|⟨_,rfl⟩|⟨n,t,rfl⟩|⟨n,t,rfl⟩|⟨y,t,rfl⟩
    · exfalso
      apply spare_out
      rcases b with f|f|f
      · exact Or.inl (f (mem_range_self _))
      · exact Or.inr (f (mem_range_self _))
      · exact allowance_out z (f (mem_range_self _))
    · exact g.insideDates t
    · rcases b with f|f|f
      · exact (mixed_out.1 (f (mem_range_self _))).elim
      · exact (mixed_out.2 (f (mem_range_self _))).elim
      · exact (excluded_mixed z (f (mem_range_self _))).elim
    · exact g.insideDates (g.costInside n t)
    · cases n with
      | zero => exact g.edgeOne t
      | succ n =>
        rcases b with f|f|f
        · exact (mixed_out.1 (f (on_short _ (Nat.zero_le _)))).elim
        · exact (mixed_out.2 (f (on_short _ (Nat.succ_pos n)))).elim
        · exact (excluded_mixed z (f (on_short _ (Nat.zero_le _)))).elim
    · rcases b with f|f|f
      · exact ((dial_separate y).1 (f (mem_range_self _))).elim
      · exact ((dial_separate y).2 (f (mem_range_self _))).elim
      · exact dial_identity f ▸ t
  · exact fun t => Or.inr (Or.inr ⟨_,Or.inr ⟨(q,z),t,rfl⟩,dial_allowed z⟩)

theorem dial_profile (b : largeSteps r) (h : dialLaw a R) (w : indexedMenu (dialCatalogue a R) u)
    (v : ∀ q, dialReady (u q)) (z : Hue) :
    showsProfile nextBit (dialTarget r z) u (atDial a R z) := by
  have t (q) := window_marks b first_rules.1 first_rules.2 (allowance z) (board_aligned (w.1 q).1.1)
  exact ⟨fun q => (t q).1.1.trans (dial_inner h w q),
    fun q => (dial_criterion b first_rules.1 first_rules.2 (allowance_closed z) (allowance_in z)
      (allowance_out z) (v q)).trans (dial_answer h w q z),
    fun q => (t q).2.1.trans (dial_outer h w q),
    fun q n => ((t q).1.2.1 n).trans (dial_cost h w q n),
    fun q n => ((t q).2.2.1 n).trans (dial_edge_cost h w q n)⟩

theorem programme_all_dials [PolishSpace P] (b : largeSteps r) (v : Continuous j)
    (w : Injective j) (h : dialLaw a R) :
    ∃ u : P → Tape, Continuous u ∧ Injective u ∧ (∀ q, u q ∈ board) ∧
      ∀ z, showsProfile nextBit (dialTarget r z) u (atDial a R z) := by
  obtain ⟨u,l,i,g,f⟩ := programme_dial v w (dial_analytic h) (dial_total _ _)
  exact ⟨u,l,i,fun q => (g.1 q).1.1,dial_profile b h g f⟩

end
end Lens

#print axioms Lens.dial_answer
#print axioms Lens.dial_profile
#print axioms Lens.programme_all_dials
