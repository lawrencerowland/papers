import RankReader
import Extremes
/-! A mark in the closure suffices in a minimal system. More generally it suffices that the comparison set can move as a whole into the open target arbitrarily close to itself. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {T : X → X} {x y z : X}
variable {K V U : Set X} {n m k t : ℕ}

def approaches (T : X → X) (K U : Set X) :=
  ∀ V : Set X, IsOpen V → K ⊆ V → ∃ n, MapsTo T^[n] K (V ∩ U)

theorem shift_move (c : Continuous T) (h : Chorus.carries T x K)
    (o : IsOpen V) (a : MapsTo T^[n] K V) :
    Often (fun t => t ∈ Chorus.move T x K V) := by
  obtain ⟨b,u⟩ := h.2.2 _ (o.preimage (c.iterate n)) a
  refine ⟨n+b,fun i => ?_⟩
  obtain ⟨t,l,d,p,g,z⟩ := u i
  exact ⟨n+t,by omega,by omega,by omega,by rw [iterate_add_apply];exact g,
    fun _ w => by rw [iterate_add_apply];exact z _ w⟩

theorem approach_success (c : Continuous T) (o : IsOpen U) (h : Chorus.carries T x K)
    (a : approaches T K U) : Diary T x U ∈ central := by
  let W := Chorus.move T x K U
  have e : positive (insert 0 W) := by
    intro L
    let I := (Finset.range L).filter (fun i => i ∈ W)
    let F := ⋂ i ∈ I, T^[i] ⁻¹' U
    have q : IsOpen F := isOpen_biInter_finset fun i _ => o.preimage (c.iterate i)
    have s : K ⊆ F := fun _ b => mem_iInter₂.mpr fun i g => (Finset.mem_filter.mp g).2.2.2 _ b
    obtain ⟨n,r⟩ := a _ q s
    apply (shift_move c h (q.inter o) r).weaken
    rintro t ⟨p,f,w⟩ i l (rfl|b)
    · exact Or.inr ⟨p,f.2,fun _ j => (w _ j).2⟩
    have u : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,b⟩
    right
    rw [Nat.add_comm]
    exact ⟨by omega,by rw [iterate_add_apply];exact mem_iInter₂.mp f.1 i u,
      fun _ j => by rw [iterate_add_apply];exact mem_iInter₂.mp (w _ j).1 i u⟩
  refine seed_central e (mem_insert _ _) ?_
  intro t b p
  exact ⟨p,((mem_insert_iff.mp b).resolve_left p.ne').2.1⟩

theorem one_in_closure (c : Continuous T) (a : Minimal T) (o : IsOpen U)
    (h : finiteTest T x (closure U) 0) : Diary T x U ∈ central := by
  obtain ⟨y,b,q⟩ := one_iff.mp h
  refine approach_success c o q ?_
  intro V l s
  obtain ⟨t,_,f⟩ := a y _ (l.inter o) (mem_closure_iff.mp b _ l (s (mem_singleton _)))
  exact ⟨t,by rintro _ rfl; exact f⟩

theorem closure_required [CompactSpace X] (c : Continuous T)
    (h : Diary T x U ∈ central) : Chorus.found T x (closure U) :=
  Chorus.required c isClosed_closure (larger_diary subset_closure h)

end
end Lens

#print axioms Lens.shift_move
#print axioms Lens.approach_success
#print axioms Lens.one_in_closure
#print axioms Lens.closure_required
