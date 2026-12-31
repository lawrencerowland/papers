import SideView
/-! The open-target, diary and closed-target answers use intersection, disjunction of answers, and union respectively. The middle line is an exact test. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}
variable {r : ℕ → ℕ} {I J : Dates}
variable {D E : Shade}

open MeasureTheory

def completeStart (x : Tape) : Prop :=
  rankReady x ∧ ∃ A, x = beginTape A ∧ ∀ W D, readable A W D → IsClosed D →
    Chorus.found nextBit x (screened D)

theorem complete_start {P : Type} {S : Set (P × Album)} {j : P → Baire} {C : ClosedInput}
    (a : IsClosed C) (b : depicts C j S) (q : P) :
    completeStart (beginTape (deposit (Nodes.graph C (j q)))) := by
  refine ⟨rank_ready a b q,_,rfl,fun W D u l => (allowed_iff _ _).mp ((permitted_tape a b).mpr ?_)⟩
  exact or_iff_not_imp_left.mpr (recover_data a b u l)

theorem side_forced (v : alternating r I)
    (h : Diary nextBit (beginTape A) (switchLamp r I D E) ∈ central) :
    ∃ W V, (V = D ∨ V = E) ∧ readable A W V := by
  obtain ⟨Z,l,t,m⟩ := central_seed h
  let W := {i : ℕ | 5*i ∈ Z}
  have z : 0 ∈ W := t
  have a : positive W := frame_positive l
  obtain ⟨V,b,g⟩ := band_choice (d:=p ∘ r) a I D E
  have e : (p ∘ r) 0 = 1 := by rw [comp_apply,v.1,p]
  refine ⟨W,V,b,side_readable a z (band_stable (frame_chain v.2.1) e _ _ _) g ?_⟩
  exact fun i w q => band_lamp v (board_aligned (mem_range_self A)) q (m _ w (by omega)).2

theorem switch_criterion (v : alternating r I) (b : IsClopen D) (d : IsClopen E)
    (q : completeStart x) :
    Diary nextBit x (switchLamp r I D E) ∈ central ↔
      Chorus.found nextBit x (screened D) ∨ Chorus.found nextBit x (screened E) := by
  refine ⟨?_,switch_sufficient v b d q.1⟩
  intro h
  obtain ⟨A,rfl,t⟩ := q.2
  obtain ⟨W,V,rfl|rfl,z⟩ := side_forced v h
  · exact Or.inl (t W V z b.1)
  · exact Or.inr (t W V z d.1)

theorem three_tests (v : alternating r I) (b : IsClopen D) (d : IsClopen E)
    (q : completeStart x) :
    identicalMarks x (switchLamp r I D E) (screened (D ∩ E)) ∧
    (Diary nextBit x (switchLamp r I D E) ∈ central ↔
      Chorus.found nextBit x (screened D) ∨ Chorus.found nextBit x (screened E)) ∧
    identicalMarks x (closure (switchLamp r I D E)) (screened (D ∪ E)) := by
  obtain ⟨a,w⟩ := switch_marks v b d (board_aligned q.1.1)
  exact ⟨a,switch_criterion v b d q,w⟩

theorem complete_program {P : Type} [TopologicalSpace P] {S : Set (P × Album)}
    {j : P → Baire} (v : Continuous j) (w : Injective j) (a : AnalyticSet S) :
    ∃ u : P → Tape, Continuous u ∧ (∀ q, completeStart (u q)) ∧
      ∀ q D, Chorus.found nextBit (u q) (screened D) ↔
        D = univ ∨ ∃ H, (q,H) ∈ S ∧ spanOf H ⊆ D := by
  obtain ⟨C,d,b⟩ := depict v w a
  refine ⟨_,begin_cont.comp (deposit_cont.comp ((continuous_graph C).comp v)),
    complete_start d b,fun q D => ?_⟩
  exact (allowed_iff _ _).symm.trans (permitted_tape d b)

end
end Lens

#print axioms Lens.complete_start
#print axioms Lens.side_forced
#print axioms Lens.switch_criterion
#print axioms Lens.three_tests
#print axioms Lens.complete_program
