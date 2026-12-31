import MinimalEntry
import LayerEntries
/-! No finiteness assumption. Even after removing any closed set from the lamp, a team minimal for simultaneous entry belongs to a single side. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {r : ℕ → ℕ} {i j t n k m : ℕ} {A B : Bank}
variable {D E M N : Shade} {K J U V : Set Tape} {x y : Tape} {I : Dates}


theorem one_rule (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (d : D ∩ E ⊆ M) (f : IsClosed M) (h : K ⊆ alignedStarts) (b : K ⊆ torch)
    (l : U ⊆ dialLamp r D E M) (q : leastEntry nextBit x K U) :
    K ⊆ screened D ∨ K ⊆ screened E ∨ K ⊆ screened M := by
  by_cases t : K ⊆ screened D
  · exact Or.inl t
  by_cases u : K ⊆ screened E
  · exact Or.inr (Or.inl u)
  refine Or.inr (Or.inr fun x j => ⟨b j,all_digits f (fun m => ?_)⟩)
  obtain ⟨W,o,k,w⟩ := entry_excludes continuous_next (screen_closed_open a).1 q t
  obtain ⟨V,p,z,c⟩ := entry_excludes continuous_next (screen_closed_open e).1 q u
  have y : K ⊆ screened (shadeNear m M) := by
    apply entry_forces continuous_next (screen_closed_open (near_clopen m M)).1 q
    intro O v r₁
    have A : K ⊆ (W ∩ V) ∩ (O ∩ cut (r m)) :=
      fun _ a => ⟨⟨k a,z a⟩,r₁ a,mem_iInter.mp (h a) _⟩
    obtain ⟨i,g'⟩ := q.2.1 _ ((o.inter p).inter (v.inter (exact_cut _).2)) A
    rcases one_layer g d h (m:=m) (t:=i) (fun _ r => ⟨(g' r).1.2.2,l (g' r).2⟩) with r|r|r
    · exact (w i (fun _ r' => ⟨(g' r').1.1.1,(g' r').2,r r'⟩)).elim
    · exact (c i (fun _ r' => ⟨(g' r').1.1.2,(g' r').2,r r'⟩)).elim
    exact ⟨i,fun _ r' => ⟨(g' r').1.2.1,(g' r').2,r r'⟩⟩
  exact (y j).2

theorem side_subplan (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (d : D ∩ E ⊆ M) (f : IsClosed M) (v : x ∈ alignedStarts)
    (o : IsOpen U) (l : U ⊆ dialLamp r D E M) (b : K ⊆ torch)
    (h : Chorus.carries nextBit x K) (w : approaches nextBit K U) :
    ∃ J ⊆ K, irredundant nextBit x J ∧
      (J ⊆ screened D ∨ J ⊆ screened E ∨ J ⊆ screened M) := by
  obtain ⟨H,r,q⟩ := pare_entry h w
  obtain ⟨J,i,p⟩ := pare q.1
  refine ⟨J,i.trans r,p,?_⟩
  rcases one_rule g a e d f (entry_is_aligned v o q) (r.trans b) l q with j|j|j
  · exact Or.inl (i.trans j)
  · exact Or.inr (Or.inl (i.trans j))
  · exact Or.inr (Or.inr (i.trans j))

theorem thin_dial (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (d : D ∩ E ⊆ M) (f : IsClosed M) (s : M ⊆ D ∪ E) (v : x ∈ board)
    (h : K ⊆ torch) (b : Chorus.carries nextBit x K) (w : approaches nextBit K (dialLamp r D E M)) :
    ∃ J ⊆ K, irredundant nextBit x J ∧ approaches nextBit J (dialLamp r D E M) := by
  obtain ⟨A,rfl⟩ := v
  obtain ⟨J,r,q,i⟩ := side_subplan g a e d f (board_aligned (mem_range_self A))
    (window_open _ a e _) Subset.rfl h b w
  exact ⟨J,r,q,enters_dial g a e s q i⟩
end
end Lens

#print axioms Lens.one_rule
#print axioms Lens.side_subplan
#print axioms Lens.thin_dial
