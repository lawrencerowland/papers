import CommonLayer
/-! The three tests also suffice separately, at the original finite budget. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {r : ℕ → ℕ} {i j t n k m : ℕ} {A B : Bank}
variable {D E M N : Shade} {K J U V : Set Tape} {x y : Tape} {I : Dates}

theorem returns_on_side (g : largeSteps r) (o : IsClopen N) (w : I.Infinite)
    (b : ∀ n ∈ I, dialRule D E M n = N) (k : K ⊆ screened N)
    (q : K ⊆ alignedStarts) (a : everyRank x K) :
    approaches nextBit K (dialLamp r D E M) := by
  intro V v h
  obtain ⟨j,e⟩ := a.2.2 _ (v.inter (screen_closed_open o).2) (subset_inter h k)
  obtain ⟨n,d,l⟩ := w.exists_gt j
  obtain ⟨t,_,s,_,_,p⟩ := (e (r n) (l.le.trans (g.2.1.id_le _))).late 0
  refine ⟨t,fun y f => ⟨(p y f).1,Or.inr (mem_iUnion.mpr ⟨n,
    enter_layer g (q f) s (p y f).2.1,?_⟩)⟩⟩
  rw [b n d]
  exact (p y f).2

theorem enters_dial (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (f : M ⊆ D ∪ E) (h : irredundant nextBit (beginTape A) K)
    (l : K ⊆ screened D ∨ K ⊆ screened E ∨ K ⊆ screened M) :
    approaches nextBit K (dialLamp r D E M) := by
  have b : K ⊆ torch := by
    rcases l with u|u|u <;> exact fun _ v => (u v).1
  have y := board_aligned (mem_range_self A)
  have z := indispensable_cut y h
  obtain ⟨B,s,i,k,v,rfl⟩ := all_minimal.mp ⟨b,h⟩
  have p := plan_exact A v i
  rcases l with u|u|u
  · exact returns_on_side g a (share_infinite 0) (fun _ d => rule_left d _ _ _) u z p.2
  · exact returns_on_side g e (share_infinite 1) (fun _ d => rule_right d _ _ _) u z p.2
  intro V o w
  obtain ⟨t,_,_,_,d⟩ := (third_moves g a e f y z u p.1 h.1.1.isCompact o w).late 0
  exact ⟨t,fun _ b => d _ b⟩

theorem dial_closure_in (r : ℕ → ℕ) (D E M : Shade) :
    closure (dialLamp r D E M) ⊆ torch :=
  closure_minimal (fun _ d => (window_bound _ _ _ _ d).1) torch_clopen.1

theorem dial_entry_iff (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (d : D ∩ E ⊆ M) (f : IsClosed M) (s : M ⊆ D ∪ E) (b : x ∈ board)
    (l : K.Finite) (h : irredundant nextBit x K) (v : K ⊆ torch) :
    approaches nextBit K (dialLamp r D E M) ↔
      K ⊆ screened D ∨ K ⊆ screened E ∨ K ⊆ screened M := by
  obtain ⟨A,rfl⟩ := b
  exact ⟨finite_rule_entry g a e d f (indispensable_cut (board_aligned (mem_range_self A)) h)
    v l (finite_separated continuous_next l h),enters_dial g a e s h⟩
end
end Lens

#print axioms Lens.returns_on_side
#print axioms Lens.enters_dial
#print axioms Lens.dial_closure_in
#print axioms Lens.dial_entry_iff
