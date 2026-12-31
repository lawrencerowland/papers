import FiniteFactor
import ApproachingMarks
import ScarceBoundary
/-! The compact set of limiting lifts over all simultaneous visits close to the marks and inside the open target. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S : Y → Y}
variable {f : X → Y} {L D : Set Y}
open Chorus

def nearVisits (S : Y → Y) (L D V : Set Y) (y : Y) :=
  Chorus.move S y L (V ∩ D)

def visitSlice (T : X → X) (x : X) (f : X → Y) (S : Y → Y)
    (L D V : Set Y) := closure ((fun n : ℕ => T^[n] x) '' nearVisits S L D V (f x))

abbrev neighbourhoods (L : Set Y) := {V : Set Y // IsOpen V ∧ L ⊆ V}

def visitPlan (T : X → X) (x : X) (f : X → Y) (S : Y → Y) (L D : Set Y) :=
  ⋂ V : neighbourhoods L, visitSlice T x f S L D V.val

theorem visit_contained (c : IsClosed K) (W : neighbourhoods L)
    (b : ∀ n ∈ nearVisits S L D W.val (f x), T^[n] x ∈ K) :
    visitPlan T x f S L D ⊆ K := by
  refine (iInter_subset _ W).trans (closure_minimal ?_ c)
  rintro _ ⟨n,v,rfl⟩
  exact b n v

theorem narrow_slice (o : IsOpen U) (b : visitPlan T x f S L D ⊆ U) :
    ∃ W : neighbourhoods L, visitSlice T x f S L D W.val ⊆ U := by
  by_contra e
  have q : (Uᶜ ∩ visitPlan T x f S L D).Nonempty := by
    apply o.isClosed_compl.isCompact.inter_iInter_nonempty _ (fun _ => isClosed_closure)
    intro F
    let V := ⋂ j ∈ F, (j : neighbourhoods L).val
    have v : IsOpen V := isOpen_biInter_finset fun i _ => i.property.1
    have g : L ⊆ V := fun _ l => mem_iInter₂.mpr fun i _ => i.property.2 l
    have r : ¬visitSlice T x f S L D V ⊆ U := fun a => e ⟨⟨V,v,g⟩,a⟩
    obtain ⟨z,m,k⟩ := not_subset.mp r
    refine ⟨z,k,mem_iInter₂.mpr fun i h => ?_⟩
    apply closure_mono _ m
    apply image_mono
    rintro t ⟨a,⟨p,l⟩,w⟩
    exact ⟨a,⟨mem_iInter₂.mp p i h,l⟩,fun r u =>
      ⟨mem_iInter₂.mp (w r u).1 i h,(w r u).2⟩⟩
  obtain ⟨_,m,h⟩ := q
  exact m (b h)

theorem visits_often (s : Continuous S) (o : IsOpen D) (h : carries S (f x) L)
    (l : approaches S L D) (V : neighbourhoods L) :
    Often (fun n => n ∈ nearVisits S L D V.val (f x)) := by
  obtain ⟨n,p⟩ := l _ V.property.1 V.property.2
  exact shift_move s h (V.property.1.inter o) p

theorem above_visits (s : Continuous S) (o : IsOpen D) (h : carries S (f x) L)
    (l : approaches S L D) (c : Continuous T) :
    carries T x (visitPlan T x f S L D) := by
  refine ⟨isClosed_iInter fun _ => isClosed_closure,?_,?_⟩
  · by_contra v
    have a : visitPlan T x f S L D ⊆ ∅ := fun y g => (v ⟨y,g⟩).elim
    obtain ⟨V,b⟩ := narrow_slice isOpen_empty a
    obtain ⟨t,_,k⟩ := (visits_often s o h l V).late 0
    exact b (subset_closure (mem_image_of_mem _ k))
  intro U u r
  obtain ⟨V,b⟩ := narrow_slice u r
  apply (visits_often s o h l V).weaken
  intro t a
  refine ⟨a.1,b (subset_closure (mem_image_of_mem _ a)),?_⟩
  let W : neighbourhoods L :=
    ⟨_,(V.property.1.inter o).preimage (s.iterate t),fun y g => a.2.2 y g⟩
  have q : visitPlan T x f S L D ⊆ T^[t] ⁻¹' visitSlice T x f S L D V.val := by
    apply visit_contained (isClosed_closure.preimage (c.iterate t)) W
    intro n g
    refine subset_closure ⟨t+n,⟨by have := g.1;omega,?_,?_⟩,iterate_add_apply _ _ _ _⟩
    · rw [iterate_add_apply]
      exact g.2.1.1
    intro y k
    rw [iterate_add_apply]
    exact (g.2.2 y k).1
  exact fun _ e => b (q e)

theorem inside_visits (a : Continuous f) (w : Semiconj f T S)
    (e : IsClosed L) (d : IsClosed U) (b : f ⁻¹' D ⊆ U) :
    visitPlan T x f S L D ⊆ U ∩ f ⁻¹' L := by
  apply subset_inter
  · apply visit_contained d ⟨univ,isOpen_univ,subset_univ _⟩
    intro n m
    apply b
    rw [mem_preimage,w.iterate_right n]
    exact m.2.1.2
  intro y g
  apply sealed_target e
  intro V o s
  have k : visitPlan T x f S L D ⊆ f ⁻¹' closure V := by
    apply visit_contained (isClosed_closure.preimage a) ⟨V,o,s⟩
    intro n m
    rw [mem_preimage,w.iterate_right n]
    exact subset_closure m.2.1.1
  exact k g
end
end Lens

#print axioms Lens.visit_contained
#print axioms Lens.narrow_slice
#print axioms Lens.visits_often
#print axioms Lens.above_visits
#print axioms Lens.inside_visits
