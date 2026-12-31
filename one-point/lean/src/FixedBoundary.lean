import WindowCut
/-! The dial preserves the exact boundary and every comparison question after any further restriction of positions. The open targets are regular open. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}
variable {r : ℕ → ℕ} {I J : Dates}
variable {D E : Shade}
variable {M N : Shade} {F : ℕ → Shade}

theorem at_some_layer (g : largeSteps r) (t : x ∈ torch) (w : x ∉ alignedStarts) :
    ∃ n, x ∈ layer r n := by
  have b : x ∈ layers r univ := by rw [all_layers g.1 g.2.1];exact ⟨t,w⟩
  obtain ⟨n,_,q⟩ := mem_iUnion₂.mp b
  exact ⟨n,q⟩

theorem closure_away (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (d : D ∩ E ⊆ M) (w : x ∉ alignedStarts) (h : x ∈ closure (dialLamp r D E M)) :
    x ∈ dialLamp r D E M := by
  have t : x ∈ torch := (closure_minimal (window_bound _ _ _ _)
    (screen_closed_open (a.union e)).1 h).1
  obtain ⟨n,q⟩ := at_some_layer g t w
  exact (layer_at g.2.1 d q).mpr (closure_at g.2.1 a e d q h)

theorem fixed_boundary (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (d : D ∩ E ⊆ M) :
    frontier (dialLamp r D E M) = (screened (D ∪ E) \ screened (D ∩ E)) ∩ alignedStarts := by
  rw [frontier,(window_open _ a e _).interior_eq]
  ext y
  constructor
  · rintro ⟨h,u⟩
    have b : y ∈ alignedStarts := by_contra fun w => u (closure_away g a e d w h)
    exact ⟨⟨(window_limit g a e _ b).mp h,fun z => u ((window_initial _ _ _ _ b).mpr z)⟩,b⟩
  · rintro ⟨⟨h,u⟩,b⟩
    exact ⟨(window_limit g a e _ b).mpr h,fun z => u ((window_initial _ _ _ _ b).mp z)⟩

theorem regular_window (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (d : D ∩ E ⊆ M) :
    interior (closure (dialLamp r D E M)) = dialLamp r D E M := by
  refine Subset.antisymm ?_ (interior_maximal subset_closure (window_open _ a e _))
  intro x u
  have h : x ∈ closure (dialLamp r D E M) := interior_subset u
  by_cases b : x ∈ alignedStarts
  · have t : x ∈ litCut := ⟨((window_limit g a e _ b).mp h).1,b⟩
    have f := fixed_inside g a e d a (share_infinite 0) (fun _ v => rule_left v _ _ _) t u
    have j := fixed_inside g a e d e (share_infinite 1) (fun _ v => rule_right v _ _ _) t u
    exact (window_initial _ _ _ _ b).mpr ⟨t.1,f.2,j.2⟩
  exact closure_away g a e d b h

theorem window_marks (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (M : Shade) (b : x ∈ alignedStarts) :
    identicalMarks x (dialLamp r D E M) (screened (D ∩ E)) ∧
    identicalMarks x (closure (dialLamp r D E M)) (screened (D ∪ E)) :=
  ⟨cut_agreement b (fun _ v => window_initial _ _ _ _ v),
    cut_agreement b (fun _ v => window_limit g a e _ v)⟩

theorem every_restriction (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (M N : Shade) (b : x ∈ alignedStarts) (V : Set Tape) :
    identicalMarks x (dialLamp r D E M ∩ V) (dialLamp r D E N ∩ V) ∧
    identicalMarks x (closure (dialLamp r D E M) ∩ V) (closure (dialLamp r D E N) ∩ V) := by
  refine ⟨cut_agreement b ?_,cut_agreement b ?_⟩ <;> intro y t
  · exact and_congr_left' ((window_initial _ _ _ _ t).trans (window_initial _ _ _ _ t).symm)
  · exact and_congr_left' ((window_limit g a e _ t).trans (window_limit g a e _ t).symm)

end
end Lens

#print axioms Lens.at_some_layer
#print axioms Lens.closure_away
#print axioms Lens.fixed_boundary
#print axioms Lens.regular_window
#print axioms Lens.window_marks
#print axioms Lens.every_restriction
