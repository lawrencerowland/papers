import ThinSections
import Mathlib.Topology.Baire.LocallyCompactRegular
/-! Avoiding a countable list in a section. Upper constraints on the whole section persist on an open patch. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
variable {T : X → X} {S : Y → Y} {x a : X} {y b : Y} {U V K : Set X} {W : Set Y}
variable {R D : Set (X × Y)} {p : Inside.Beta} {n : ℕ}

def overAt (R : Set (X × Y)) (b : Y) : Set X := {a | (a,b) ∈ R}

theorem open_above (d : IsClosed R) (o : IsOpen U) : IsOpen {b | overAt R b ⊆ U} := by
  let F := R ∩ Prod.fst ⁻¹' Uᶜ
  have s : IsClosed F := d.inter (o.isClosed_compl.preimage continuous_fst)
  have e : {b | overAt R b ⊆ U} = (Prod.snd '' F)ᶜ := by
    ext b
    constructor
    · rintro h ⟨⟨a,z⟩,⟨l,q⟩,v⟩
      change z = b at v
      subst z
      exact q (h l)
    exact fun r a h => by_contra fun q => r ⟨(a,b),⟨h,q⟩,rfl⟩
  rw [e]
  exact (s.isCompact.image continuous_snd).isClosed.isOpen_compl

theorem avoid_list {F : Set X} (q : F.Countable) (d : IsClosed R)
    (e : ∀ a, Dense {b : Y | (a,b) ∉ R}) (o : IsOpen W) (v : y ∈ W) :
    ∃ z ∈ W, ∀ a ∈ overAt R z, a ∉ F := by
  letI := q.to_subtype
  let P := fun a : F => {z | (a.val,z) ∉ R}
  have s : ∀ a, IsOpen (P a) := fun a =>
    d.isOpen_compl.preimage (continuous_const.prod_mk continuous_id)
  obtain ⟨z,u,h⟩ := (dense_iInter_of_isOpen s (fun a => e _)).exists_mem_open o ⟨y,v⟩
  exact ⟨z,h,fun a w l => mem_iInter.mp u ⟨a,l⟩ w⟩

theorem section_entry (c : Continuous T) (m : Minimal T) (r : Continuous S) (g : Minimal S)
    (o : IsOpen U) (q : (frontier U).Countable) (s : x ∉ closure U)
    (k : IsOpen W) (v : y ∈ W) (u : ∀ t : ℕ, 0 < t → S^[t] y ∈ W → T^[t] x ∈ U) :
    approaches T (Chorus.fibre T x S y) U := by
  let A := pairTrace T x S y
  have d : IsClosed A := isClosed_closure
  have localise : ∀ z ∈ W, overAt A z ⊆ closure U := by
    intro z l a h
    refine closure_mono ?_ (pair_local k l h)
    rintro _ ⟨t,i,j,rfl⟩
    exact u _ i j
  have b : Dense Aᶜ := thin_pair_trace c m r g d (fun h => s (localise y v h))
    (fun _ _ _ _ _ _ _ _ h => h)
  have e := thin_sections m r g d b (fun n _ _ => pair_move c r n)
  intro V a f
  have j : overAt A y ⊆ V := fun _ l => f (over_start.mp l)
  obtain ⟨z,⟨p,l⟩,w⟩ := avoid_list q d e (k.inter (open_above d a))
    (show y ∈ _ from ⟨v,j⟩)
  have w' : overAt A z ⊆ U := by
    intro b h
    by_contra n
    exact w _ h ⟨localise z p h,fun t => n (interior_subset t)⟩
  obtain ⟨t,_,h⟩ := g y _ (open_above d (a.inter o)) ⟨z,subset_inter l w'⟩
  exact ⟨t,fun _ l => h (pair_move c r t (over_start.mpr l))⟩

theorem entry_if_here (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (h : x ∈ closure U) : compactEntry T x U := by
  refine ⟨{x},singleton_subset_iff.mpr h,carries_self c m x,?_⟩
  intro V a v
  obtain ⟨n,_,q⟩ := m x _ (a.inter o) (mem_closure_iff.mp h _ a (v (mem_singleton _)))
  exact ⟨n,by rintro _ rfl;exact q⟩

theorem listed_boundary (c : Continuous T) (m : Minimal T)
    (o : IsOpen U) (q : (frontier U).Countable) (x : X) :
    Diary T x U ∈ central ↔ compactEntry T x U := by
  refine ⟨?_,fun ⟨_,_,h,a⟩ => approach_success c o h a⟩
  rintro ⟨Y,i,j,b,S,r,g,y,W,k,v,h⟩
  by_cases s : x ∈ closure U
  · exact entry_if_here c m o s
  have u : ∀ t : ℕ, 0 < t → S^[t] y ∈ W → T^[t] x ∈ U := fun _ e l => (h _ e l).2
  exact ⟨_,Chorus.contained isClosed_closure ⟨W,k,v⟩
    (fun _ e l => subset_closure (u _ e l)),Chorus.solid c r g x y,
    section_entry c m r g o q s k v u⟩
end
end Lens

#print axioms Lens.open_above
#print axioms Lens.avoid_list
#print axioms Lens.section_entry
#print axioms Lens.entry_if_here
#print axioms Lens.listed_boundary
