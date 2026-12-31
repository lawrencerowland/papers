import ClosedArrivals
import AvoidListed
/-! An obstruction to entry must touch the boundary in the common phase of the moving start with bounded gaps. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {A S B : Dates} {t m d : ℕ} {i j : ℕ × ℕ+}

def touchesClock (T : X → X) (x : X) (F : Set X) : Dates :=
  {t | 0 < t ∧ ∃ y ∈ commonPhase T x, T^[t] y ∈ F}

theorem passing_often (a : A ∈ central) : Often (fun t => t ∈ A) := by
  obtain ⟨S,h,b,g⟩ := central_seed a
  exact (retained_late h (0,1)).weaken fun t e => g _ (retained_member b e.2) e.1

theorem entry_phase (c : Continuous T) (o : IsOpen U) (h : leastEntry T x K U) :
    K ⊆ commonPhase T x := by
  intro y t d p
  have b := prune c h.1 (power_closed T x d) (power_start T x d) p
    (fun _ e => power_shift c e)
  have g := prune_entry c h.1 o (power_closed T x d) p (fun _ e => power_shift c e) h.2.1
  exact ((h.2.2 _ (inter_subset_left _ _) b g).symm.subset t).2

theorem sparse_edge (c : Continuous T) (o : IsOpen U)
    (q : ¬ Often (fun t => t ∈ touchesClock T x (frontier U))) :
    Diary T x U ∈ central ↔ compactEntry T x U := by
  refine ⟨?_,fun ⟨_,_,h,a⟩ => approach_success c o h a⟩
  intro h
  by_contra e
  obtain ⟨K,b,_,_,w⟩ := edge_witness c h e
  apply q
  apply (passing_often w).weaken
  rintro t ⟨_,u,_,y,k,i⟩
  exact ⟨u,y,b k,i⟩

theorem spare_dates (c : Continuous T) (o : IsOpen U)
    (q : ¬ Often (fun t => t ∈ touchesClock T x (U \ V))) (h : leastEntry T x K U) :
    approaches T K V := by
  intro P a l
  by_contra b
  obtain ⟨n,v⟩ := h.2.1 _ a l
  apply q
  apply (shift_move c h.1 (a.inter o) v).weaken
  rintro t ⟨i,_,f⟩
  have u : ¬ MapsTo T^[t] K (P ∩ V) := fun r => b ⟨t,r⟩
  unfold MapsTo at u
  push_neg at u
  obtain ⟨z,s,g⟩ := u
  exact ⟨i,z,entry_phase c o h s,(f _ s).2,fun r => g ⟨(f _ s).1,r⟩⟩

theorem protect_minimal (c : Continuous T) (o : IsOpen U) (a : IsOpen V)
    (q : ¬ Often (fun t => t ∈ touchesClock T x (U \ V)))
    (v : ¬ Often (fun t => t ∈ touchesClock T x (V \ U))) (h : leastEntry T x K U) :
    leastEntry T x K V := by
  refine ⟨h.1,spare_dates c o q h,?_⟩
  intro J s b f
  obtain ⟨L,i,g⟩ := pare_entry b f
  have e := h.2.2 L (i.trans s) g.1 (spare_dates c a v g)
  exact Subset.antisymm s (e.symm.subset.trans i)
end
end Lens

#print axioms Lens.passing_often
#print axioms Lens.entry_phase
#print axioms Lens.sparse_edge
#print axioms Lens.spare_dates
#print axioms Lens.protect_minimal
