import ApproachingMarks
import DateBands
/-! Joint visits through an open question form a set of good dates even for an infinite team. Approaching a closed region leaves a carrying intersection. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]


def compactEntry (T : X → X) (x : X) (U : Set X) :=
  ∃ K ⊆ closure U, Chorus.carries T x K ∧ approaches T K U

theorem enters_jointly (c : Continuous T) (o : IsOpen U) (h : Chorus.carries T x K)
    (a : approaches T K U) : Chorus.move T x K U ∈ central := by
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
  exact (mem_insert_iff.mp b).resolve_left p.ne'

theorem entry_multiple (c : Continuous T) (o : IsOpen U) (h : Chorus.carries T x K)
    (a : approaches T K U) (v : IsOpen V) (d : K ⊆ V) (i : 0 < n) :
    ∃ t ∈ Chorus.move T x K (V ∩ U), n ∣ t := by
  apply central_multiple _ i
  apply enters_jointly c (v.inter o) h
  intro F f b
  obtain ⟨t,r⟩ := a _ (f.inter v) (subset_inter b d)
  exact ⟨t,fun _ j => ⟨(r j).1.1,(r j).1.2,(r j).2⟩⟩

theorem approach_intersection (c : Continuous T) (h : Chorus.carries T x K)
    (d : IsClosed J) (a : approaches T K J) : Chorus.carries T x (K ∩ J) := by
  have b (V : Set X) (o : IsOpen V) (w : K ∩ J ⊆ V) :
      Often (fun t => t ∈ Chorus.move T x (K ∩ J) V) := by
    have i : K ⊆ V ∪ Jᶜ := fun _ u => or_iff_not_imp_right.mpr fun e => w ⟨u,not_not.mp e⟩
    obtain ⟨t,r⟩ := a _ (o.union d.isOpen_compl) i
    apply (shift_move c h o (n:=t) (fun _ j => (r j).1.resolve_right
      (fun p => p (r j).2))).weaken
    exact fun _ u => ⟨u.1,u.2.1,fun _ j => u.2.2 _ j.1⟩
  refine ⟨h.1.inter d,?_,b⟩
  by_contra v
  obtain ⟨_,_,_,z,_⟩ := (b ∅ isOpen_empty (fun _ k => (v ⟨_,k⟩).elim)).late 0
  exact z

theorem close_entry (c : Continuous T) (h : Chorus.carries T x K) (a : approaches T K U) :
    Chorus.carries T x (K ∩ closure U) ∧ approaches T (K ∩ closure U) U := by
  constructor
  · apply approach_intersection c h isClosed_closure
    intro W o s
    obtain ⟨t,p⟩ := a _ o s
    exact ⟨t,fun _ q => ⟨(p q).1,subset_closure (p q).2⟩⟩
  intro W o s
  have u : K ⊆ W ∪ (closure U)ᶜ := fun _ r => or_iff_not_imp_right.mpr fun e => s ⟨r,not_not.mp e⟩
  obtain ⟨t,p⟩ := a _ (o.union isClosed_closure.isOpen_compl) u
  exact ⟨t,fun _ r => ⟨(p r.1).1.resolve_right
    (fun z => z (subset_closure (p r.1).2)),(p r.1).2⟩⟩

theorem compact_entry_iff (c : Continuous T) :
    compactEntry T x U ↔ ∃ K, Chorus.carries T x K ∧ approaches T K U := by
  refine ⟨fun ⟨K,_,w⟩ => ⟨K,w⟩,fun ⟨K,h,a⟩ => ?_⟩
  exact ⟨_,inter_subset_right _ _,close_entry c h a⟩
end
end Lens

#print axioms Lens.enters_jointly
#print axioms Lens.entry_multiple
#print axioms Lens.approach_intersection
#print axioms Lens.close_entry
#print axioms Lens.compact_entry_iff
