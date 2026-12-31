import SplittingTape
/-! A countably infinite irredundant plan. All its points have a common origin of the clocks. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open PiNat
variable [Layout] {i j k n t m : ℕ} {x y z a : Tape} {K U : Set Tape} {f : Tape → Bool}

theorem dots_tend : Tendsto dot atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_gt_atTop i] with n b
  exact if_neg b.ne

theorem dots_closed : spanOf dot = insert 0 (range dot) := by
  refine Subset.antisymm (closure_minimal (subset_insert _ _)
    dots_tend.isCompact_insert_range.isClosed) ?_
  exact insert_subset (isClosed_closure.mem_of_tendsto dots_tend
    (eventually_of_forall (begins dot))) subset_closure

theorem countable_plan :
    ∃ x ∈ board, ∃ K ⊆ torch, irredundant nextBit x K ∧ K.Countable ∧ K.Infinite := by
  obtain ⟨u,_,_,b,d⟩ := universal_images (j₀:=@id Baire) continuous_id injective_id
    (list_analytic isClosed_univ.analyticSet dot)
  let q : Baire := fun _ => 0
  have l : displayedPlan (u q) (insert 0 (spanOf dot)) :=
    (d.2.1 q _).mpr (Or.inr ⟨dot,0,⟨mem_univ _,rfl⟩,rfl⟩)
  obtain ⟨K,a,h,m⟩ := l
  have w : InjOn screen K := by
    obtain ⟨A,l⟩ := b q
    rw [←l] at h
    exact one_per_colour a h
  refine ⟨u q,b q,K,a,h,countable_of_injective_of_countable_image w ?_,
    Set.Infinite.of_image screen ?_⟩
  · rw [m,dots_closed]
    exact ((countable_range _).insert _).insert _
  · rw [m]
    exact (infinite_range_of_injective dot_inj).mono
      (subset_closure.trans (subset_insert _ _))

theorem lone_hit (b : x ∈ board) (d : K ⊆ torch) (v : irredundant nextBit x K)
    (g : a ∈ K) : onlyNow nextBit K a ∧ x ∈ avoids nextBit a := by
  have u := board_aligned b
  have k := indispensable_cut u v
  refine ⟨fun y l i p e => cut_transverse (k l) i p (e.symm ▸ k g),fun i => ?_⟩
  by_cases m : i = 0
  · subst i
    change x ≠ a
    exact fun e => (on_board b).1 (e.symm ▸ d g)
  · exact fun e => cut_transverse u i (Nat.pos_of_ne_zero m) (e.symm ▸ k g)
end
end Lens

#print axioms Lens.dots_tend
#print axioms Lens.dots_closed
#print axioms Lens.countable_plan
#print axioms Lens.lone_hit
