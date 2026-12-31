import CompactApproach
import CutCarriers
/-! Directed limits and period sections retain simultaneous entry. The limiting compact set may have arbitrarily many points. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]


theorem inside_before {ι : Type} [Nonempty ι] {F : ι → Set X}
    (u : Directed (· ⊇ ·) F) (v : ∀ i, Chorus.carries T x (F i)) (o : IsOpen V)
    (h : (⋂ i, F i) ⊆ V) : ∃ i, F i ⊆ V := by
  by_contra! e
  let D (i) := F i ∩ Vᶜ
  have a : Directed (· ⊇ ·) D := by
    intro i j
    obtain ⟨k,b,c⟩ := u i j
    exact ⟨k,inter_subset_inter b Subset.rfl,inter_subset_inter c Subset.rfl⟩
  have b (i) : (D i).Nonempty := by
    obtain ⟨y,w,g⟩ := not_subset.mp (e i)
    exact ⟨y,w,g⟩
  have c (i) : IsClosed (D i) := (v i).1.inter o.isClosed_compl
  obtain ⟨y,g⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D a b
    (fun i => (c i).isCompact) c
  exact (mem_iInter.mp g (Classical.arbitrary ι)).2
    (h (mem_iInter.mpr fun i => (mem_iInter.mp g i).1))

theorem directed_entry {ι : Type} [Nonempty ι] {F : ι → Set X}
    (u : Directed (· ⊇ ·) F) (v : ∀ i, Chorus.carries T x (F i))
    (a : ∀ i, approaches T (F i) U) : approaches T (⋂ i, F i) U := by
  intro W o d
  obtain ⟨i,p⟩ := inside_before u v o d
  obtain ⟨t,r⟩ := a i _ o p
  exact ⟨t,fun _ g => r (mem_iInter.mp g i)⟩

theorem prune_entry (c : Continuous T) (h : Chorus.carries T x K) (o : IsOpen U)
    (d : IsClosed J) (p : 0 < n) (s : ∀ t, n ∣ t → MapsTo T^[t] J J)
    (a : approaches T K U) : approaches T (K ∩ J) U := by
  intro V v l
  have q : K ⊆ V ∪ Jᶜ := fun _ b => or_iff_not_imp_right.mpr fun e => l ⟨b,not_not.mp e⟩
  obtain ⟨t,⟨_,_,f⟩,r⟩ := entry_multiple c o h a (v.union d.isOpen_compl) q p
  exact ⟨t,fun _ g => ⟨(f _ g.1).1.resolve_right (fun k => k (s _ r g.2)),(f _ g.1).2⟩⟩

theorem trim_entry [Layout] {x : Tape} {K U : Set Tape} (b : x ∈ alignedStarts)
    (q : Chorus.carries nextBit x K) (o : IsOpen U) (a : approaches nextBit K U) :
    approaches nextBit (K ∩ alignedStarts) U := by
  have w : Directed (· ⊇ ·) (fun k => K ∩ cut k) := by
    intro k l
    exact ⟨max k l,inter_subset_inter Subset.rfl (cut_down (le_max_left _ _)),
      inter_subset_inter Subset.rfl (cut_down (le_max_right _ _))⟩
  have z (k : ℕ) : Chorus.carries nextBit x (K ∩ cut k) :=
    prune continuous_next q (cut_closed _) (mem_iInter.mp b k) (clock_pos k)
      (fun _ d => power_shift continuous_next d)
  have e : K ∩ alignedStarts = ⋂ k, K ∩ cut k := by
    ext y
    exact ⟨fun a => mem_iInter.mpr fun i => ⟨a.1,mem_iInter.mp a.2 i⟩,
      fun a => ⟨(mem_iInter.mp a 0).1,mem_iInter.mpr fun i => (mem_iInter.mp a i).2⟩⟩
  rw [e]
  exact directed_entry w z (fun i => prune_entry continuous_next q o (cut_closed _) (clock_pos _)
    (fun _ d => power_shift continuous_next d) a)
end
end Lens

#print axioms Lens.inside_before
#print axioms Lens.directed_entry
#print axioms Lens.prune_entry
#print axioms Lens.trim_entry
