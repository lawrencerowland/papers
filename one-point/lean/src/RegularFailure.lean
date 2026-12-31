import BroadLayers
import TapeClassification
/-! Disjoint regular open targets on one and the same machine can all give dynamical central syndetic diaries and none contains a carrier, for every starting point with the fixed diary. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}
variable {r : ℕ → ℕ} {I J : Dates}

theorem prepared_layers :
    ∃ r : ℕ → ℕ, r 0 = 0 ∧ StrictMono r ∧ reachesEverywhere r ∧
      ∀ x : Tape, Diary nextBit x torch = tapeCalendar →
      ∀ I : Dates, (Diary nextBit x (layers r I) ∈ central ↔ I.Infinite) ∧
        ¬Chorus.found nextBit x (layers r I) := by
  obtain ⟨L,b⟩ := approach_cut
  obtain ⟨r,e,g,d,w⟩ := shared_bands clock_chain_law (fun _ => tapeCalendar) (fun _ => torch_day) L
  refine ⟨r,e,g,b r d,fun x q I => ⟨?_,no_layer_marks (diary_aligned q) _ _⟩⟩
  rw [across_layers (diary_aligned q),q]
  exact w 0 _

theorem closure_marks (h : Diary nextBit x torch = tapeCalendar) (w : litCut ⊆ closure U) :
    Chorus.found nextBit x (closure U) := by
  apply trim_found (diary_aligned h) w
  apply (Chorus.target continuous_next torch_clopen).mp
  rw [h];exact torch_day

theorem regular_failure :
    ∃ F : ℕ → Set Tape, Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      (∀ i, IsOpen (F i) ∧ interior (closure (F i)) = F i ∧
        closure (F i) = F i ∪ litCut ∧ frontier (F i) = litCut) ∧
      ∀ i x, Diary nextBit x torch = tapeCalendar →
        Diary nextBit x (F i) ∈ central ∧ ¬Chorus.found nextBit x (F i) ∧
          Chorus.found nextBit x (closure (F i)) := by
  obtain ⟨r,e,g,a,h⟩ := prepared_layers
  refine ⟨fun i => layers r (share i),fun _ _ q => separate_layers g (share_disjoint q),fun i => ?_,
    fun i x b => ⟨((h _ b _).1).mpr (share_infinite i),(h _ b _).2,
      closure_marks b (a _ (share_infinite i))⟩⟩
  have t : (share i)ᶜ.Infinite := (share_infinite (i+1)).mono
    (fun _ b d => Set.disjoint_left.mp (share_disjoint (Nat.ne_of_lt (Nat.lt_succ_self i))) d b)
  have w := layer_closure e g a (share_infinite i)
  have o := layers_open r (share i)
  refine ⟨o,regular_layers e g a t,w,?_⟩
  dsimp only
  rw [frontier,w,o.interior_eq]
  ext y
  exact ⟨fun q => q.1.resolve_left q.2,fun q => ⟨Or.inr q,fun z => (all_outside _ _ z).2 q.2⟩⟩

end
end Lens

#print axioms Lens.prepared_layers
#print axioms Lens.closure_marks
#print axioms Lens.regular_failure
