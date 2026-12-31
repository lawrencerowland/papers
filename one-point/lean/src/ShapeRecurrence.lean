import ShapeSpace
/-! An entering plan with no proper entering subplan returns in Hausdorff distance through the open target. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}
variable {x a : X} {U V K : Set X} {n : ℕ} {J L : NonemptyCompacts X}

theorem entry_covers (c : Continuous T) (h : leastEntry T x K U)
    {ε : ℝ} (l : 0 < ε) : ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ n : ℕ,
      MapsTo T^[n] K (V ∩ U) → K ⊆ thickening ε (T^[n] '' K) := by
  let B := fun y : K => ball y.val (ε/2)
  have b : K ⊆ ⋃ y, B y := fun y a => mem_iUnion.mpr ⟨⟨y,a⟩,mem_ball_self (half_pos l)⟩
  obtain ⟨F,v⟩ := h.1.1.isCompact.elim_finite_subcover B (fun _ => isOpen_ball) b
  have a (y : K) : ¬ K ⊆ (B y)ᶜ :=
    fun g => g y.property (mem_ball_self (half_pos l))
  choose W o g w using fun y => entry_excludes c isOpen_ball.isClosed_compl h (a y)
  refine ⟨⋂ y ∈ F, W y,isOpen_biInter_finset fun y _ => o y,
    fun _ z => mem_iInter₂.mpr fun y _ => g y z,fun n f z u => ?_⟩
  obtain ⟨y,r,s⟩ := mem_iUnion₂.mp (v u)
  have k : (T^[n] '' K ∩ B y).Nonempty := by
    by_contra e
    exact w y n fun d j => ⟨mem_iInter₂.mp (f j).1 y r,(f j).2,
      fun a => e ⟨_,mem_image_of_mem _ j,a⟩⟩
  obtain ⟨p,d,e⟩ := k
  exact mem_thickening_iff.mpr ⟨p,d,(dist_triangle_right z p y.val).trans_lt
    ((add_lt_add (mem_ball.mp s) (mem_ball.mp e)).trans_eq (add_halves _))⟩

theorem entry_shape (c : Continuous T) (o : IsOpen U) (h : leastEntry T x (J : Set X) U) :
    jointEntry T x (J : Set X) U (sendShape c) J := by
  intro V a f W w v
  obtain ⟨ε,e,l⟩ := Metric.isOpen_iff.mp w J v
  have q := half_pos e
  obtain ⟨P,p,b,z⟩ := entry_covers c h q
  let A := (V ∩ P) ∩ thickening (ε/2) (J : Set X)
  have i : IsOpen A := (a.inter p).inter isOpen_thickening
  obtain ⟨t,j⟩ := h.2.1 A i (subset_inter (subset_inter f b) (self_subset_thickening q _))
  apply (shift_move c h.1 (i.inter o) j).weaken
  rintro n ⟨m,g,k⟩
  refine ⟨⟨m,⟨g.1.1.1,g.2⟩,fun _ u => ⟨(k _ u).1.1.1,(k _ u).2⟩⟩,l ?_⟩
  rw [mem_ball,Metric.NonemptyCompacts.dist_eq,shape_iterate]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist q.le ?_ ?_) (half_lt_self e)
  · rintro _ ⟨y,r,rfl⟩
    obtain ⟨d,s,u⟩ := mem_thickening_iff.mp (k y r).1.2
    exact ⟨d,s,u.le⟩
  intro y r
  obtain ⟨d,s,u⟩ := mem_thickening_iff.mp (z n (fun _ u => ⟨(k _ u).1.1.2,(k _ u).2⟩) r)
  exact ⟨d,s,u.le⟩
end
end Lens

#print axioms Lens.entry_covers
#print axioms Lens.entry_shape
