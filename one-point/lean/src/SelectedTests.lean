import ScarceBoundary
/-! Comparison by every choice of dates sees precisely inclusion of closures. A dense sample of observers using only basic neighbourhoods suffices. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]

def observes (T : X → X) (x : X) (U : Set X) (A : Dates) :=
  Diary T x U ∩ A ∈ central

theorem selected_order (c : Continuous T) (m : Minimal T) (w : IsOpen V)
    (h : closure U ⊆ closure V) (x : X) (A : Dates) :
    observes T x U A → observes T x V A := by
  intro b
  obtain ⟨Y,q,r,e,S,g,p,y,E,o,k,j⟩ := remove_sparse b
    (thin_difference c m w (subset_closure.trans h) x)
  refine ⟨Y,q,r,e,S,g,p,y,E,o,k,fun i u v => ?_⟩
  obtain ⟨⟨f,l⟩,a⟩ := j i u v
  exact ⟨by by_contra t;exact a ⟨f,t⟩,l⟩

theorem observes_self (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (v : IsOpen V) (h : x ∈ closure U) (k : x ∈ V) :
    observes T x U (Diary T x V) := by
  have a : x ∈ closure (U ∩ V) := by
    apply mem_closure_iff.mpr
    intro W b s
    obtain ⟨y,⟨f,g⟩,r⟩ := mem_closure_iff.mp h _ (b.inter v) ⟨s,k⟩
    exact ⟨y,f,r,g⟩
  have e : Diary T x U ∩ Diary T x V = Diary T x (U ∩ V) := by
    ext t
    simp only [Diary,mem_inter_iff,mem_setOf_eq]
    tauto
  unfold observes
  rw [e]
  exact one_in_closure c m (o.inter v) (one_iff.mpr ⟨_,a,carries_self c m x⟩)

theorem observes_closure {B : Set (Set X)} (c : Continuous T) (m : Minimal T)
    (o : IsOpen U) (b : IsTopologicalBasis B) (x : X) :
    x ∈ closure U ↔ ∀ W ∈ B, x ∈ W → observes T x U (Diary T x W) := by
  refine ⟨fun h _ w k => observes_self c m o (b.isOpen w) h k,fun h => ?_⟩
  apply mem_closure_iff.mpr
  intro V g j
  obtain ⟨W,s,v,t⟩ := b.exists_subset_of_mem_open j g
  obtain ⟨i,⟨a,e⟩,_⟩ := central_multiple (h W s v) (show 0 < 1 by decide)
  exact ⟨_,t e.2,a.2⟩

theorem basic_order {B : Set (Set X)} (c : Continuous T) (m : Minimal T)
    (o : IsOpen U) (w : IsOpen V) (b : IsTopologicalBasis B) (d : Dense J) :
    closure U ⊆ closure V ↔
      ∀ x ∈ J, ∀ W ∈ B, x ∈ W →
        observes T x U (Diary T x W) → observes T x V (Diary T x W) := by
  refine ⟨fun h x _ W _ _ => selected_order c m w h x _,fun h => ?_⟩
  apply closure_minimal _ isClosed_closure
  intro x j
  by_contra a
  obtain ⟨y,⟨f,g⟩,s⟩ := dense_iff_inter_open.mp d _
    (o.inter isClosed_closure.isOpen_compl) ⟨x,j,a⟩
  exact g ((observes_closure c m w b y).mpr fun W r v =>
    h y s W r v (observes_self c m o (b.isOpen r) (subset_closure f) v))

theorem selected_iff (c : Continuous T) (m : Minimal T) (o : IsOpen U) (w : IsOpen V)
    (d : Dense J) :
    closure U ⊆ closure V ↔ ∀ x ∈ J, ∀ A, observes T x U A → observes T x V A := by
  refine ⟨fun h x _ => selected_order c m w h x,fun h => ?_⟩
  exact (basic_order c m o w isTopologicalBasis_opens d).mpr fun x j W _ _ => h x j _
end
end Lens

#print axioms Lens.selected_order
#print axioms Lens.observes_self
#print axioms Lens.observes_closure
#print axioms Lens.basic_order
#print axioms Lens.selected_iff
