import FixedBoundary
/-! The third group of layers asks for progressively finer digits. Exact-rank copies give all marks one common date of entry into the open window. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}
variable {r : ℕ → ℕ} {I J : Dates}
variable {D E : Shade}
variable {M N : Shade} {F : ℕ → Shade}

theorem copied_colour (g : largeSteps r) (p' : 0 < n) (x y : Tape)
    (b : ∀ i < r n, y.val i = x.val i) :
    take n (screen x) = take n (screen y) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p'.ne'
  funext i
  have h := expands i.isLt
  have j : 5*p m.succ + 4 < r m.succ := g.2.2.2 m
  exact congrArg printBit (b (5*p i.val+3) (by omega)).symm

theorem enter_layer (g : largeSteps r) (b : x ∈ alignedStarts)
    (p : inBand clockSize (r n) t) (l : nextBit^[t] x ∈ torch) :
    nextBit^[t] x ∈ layer r n :=
  ⟨l,(read_cut b _ _).mpr p.1,fun a =>
    p.2 (dvd_trans (clock_chain (g.2.1 (Nat.lt_succ_self _))) ((read_cut b _ _).mp a))⟩

theorem third_moves (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (d : M ⊆ D ∪ E) (b : x ∈ alignedStarts) (f : K ⊆ alignedStarts)
    (m : K ⊆ screened M) (h : preciseRank x K) (p : IsCompact K)
    (o : IsOpen V) (w : K ⊆ V) :
    Often (fun t => t ∈ Chorus.move nextBit x K (V ∩ dialLamp r D E M)) := by
  let U := V ∩ screened (D ∪ E)
  have l : K ⊆ U := fun _ z => ⟨w z,(m z).1,d (m z).2⟩
  obtain ⟨i,A,_,u,y⟩ := tape_near p (o.inter (screen_closed_open (a.union e)).2) l
  obtain ⟨n,j,s⟩ := (share_infinite 2).exists_gt i
  let B := U ∩ screen ⁻¹' shadeNear n M
  have close (z : Tape) (q : z ∈ K) (v : Tape) (v' : ∀ k < r n, v.val k = z.val k) :
      v ∈ B := by
    refine ⟨y _ (u _ q) _ (fun k h => v' _ (h.trans (s.trans_le (g.2.1.id_le _)))),?_⟩
    exact ⟨screen z,(m q).2,copied_colour g (by omega) _ _ v'⟩
  apply (h _ B close).weaken
  rintro t ⟨q,t',v,z⟩
  have enter (u : Tape) (b : u ∈ alignedStarts) (l : nextBit^[t] u ∈ B) :
      nextBit^[t] u ∈ V ∩ dialLamp r D E M := by
    refine ⟨l.1.1,Or.inr (mem_iUnion.mpr ⟨n,enter_layer g b q l.1.2.1,?_⟩)⟩
    rw [rule_extra j]
    exact ⟨l.1.2.1,l.1.2.2,l.2⟩
  exact ⟨t',enter _ b v,fun _ c => enter _ (f c) (z _ c)⟩

theorem third_success (g : largeSteps r) (a : IsClopen D) (e : IsClopen E)
    (d : M ⊆ D ∪ E) (b : x ∈ alignedStarts) (f : K ⊆ alignedStarts)
    (m : K ⊆ screened M) (h : preciseRank x K) (p : IsCompact K) :
    Diary nextBit x (dialLamp r D E M) ∈ central := by
  let A := dialLamp r D E M
  let W := Chorus.move nextBit x K A
  have v : positive (insert 0 W) := by
    intro L
    let I := (Finset.range L).filter (fun i => i ∈ W)
    let V := ⋂ i ∈ I, nextBit^[i] ⁻¹' A
    have o : IsOpen V := isOpen_biInter_finset fun i _ =>
      (window_open _ a e _).preimage (continuous_next.iterate i)
    have l : K ⊆ V := fun _ b => mem_iInter₂.mpr fun i w => (Finset.mem_filter.mp w).2.2.2 _ b
    apply (third_moves g a e d b f m h p o l).weaken
    rintro t ⟨t',y,q⟩ i j (rfl|w)
    · exact Or.inr ⟨t',y.2,fun _ u => (q _ u).2⟩
    have u : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j,w⟩
    right
    rw [Nat.add_comm]
    exact ⟨by omega,by rw [iterate_add_apply];exact mem_iInter₂.mp y.1 i u,
      fun _ z => by rw [iterate_add_apply];exact mem_iInter₂.mp (q _ z).1 i u⟩
  refine seed_central v (mem_insert _ _) ?_
  intro t w t'
  exact ⟨t',((mem_insert_iff.mp w).resolve_left t'.ne').2.1⟩

end
end Lens

#print axioms Lens.copied_colour
#print axioms Lens.enter_layer
#print axioms Lens.third_moves
#print axioms Lens.third_success
