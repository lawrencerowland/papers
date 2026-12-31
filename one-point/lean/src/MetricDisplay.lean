import SimultaneousCodes
/-! A family of open questions admits a single compact metrizable proximal clopen resolution precisely when only countably many closures occur. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Chorus
variable {ι X : Type} [TopologicalSpace X] {T : X → X}
variable {D : ι → Set X} {x : X}
variable {Y : Type} [TopologicalSpace Y] {S : Y → Y} {f : Y → X} {V : ι → Set Y}
variable {Z : Set (Monitored ι X)}

def admitsMetricDisplay (T : X → X) (D : ι → Set X) :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
    (S : Y → Y) (f : Y → X) (V : ι → Set Y), completeReadings S T f V D

theorem count_regular [CompactSpace Y] [SecondCountableTopology Y]
    (v : Surjective f) (h : ∀ i, resolvesOpen f (D i) (V i)) :
    (range (fun i => closure (D i))).Countable := by
  have c (i) : ∃ t : Finset (countableBasis Y), V i = t.toSet.sUnion :=
    eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open _
      (isBasis_countableBasis Y) (V i) (h i).1.1.isCompact (h i).1.2
  choose B w using c
  let J := range (fun i => closure (D i))
  have a (j : J) : ∃ i, closure (D i) = j.val := j.property
  choose g b using a
  have e : Injective (fun j : J => B (g j)) := by
    intro i j q
    dsimp only at q
    have t : V (g i) = V (g j) := by rw [w,w,q]
    apply Subtype.ext
    rw [← b i,← b j]
    exact Subset.antisymm (projection_inclusion v (h _) (h _) t.subset)
      (projection_inclusion v (h _) (h _) t.symm.subset)
  exact countable_coe_iff.mp e.countable

theorem display_bound (h : admitsMetricDisplay T D) :
    (range (fun i => closure (D i))).Countable := by
  obtain ⟨Y,t,r,e,S,f,V,g⟩ := h
  letI : MetricSpace Y := metrizableSpaceMetric Y
  exact count_regular g.onto g.codes

theorem metric_display [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (c : Continuous T) (m : Minimal T) (o : ∀ i, IsOpen (D i)) :
    admitsMetricDisplay T D ↔ (range (fun i => closure (D i))).Countable := by
  refine ⟨display_bound,fun h => ?_⟩
  let J := range (fun i => closure (D i))
  letI : Countable J := h.to_subtype
  let k (i : ι) : J := ⟨_,mem_range_self i⟩
  let Q (j : J) := interior j.val
  obtain ⟨Z,s,S,b⟩ := single_display c m (D:=Q) (fun _ => isOpen_interior)
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp s.isCompact
  refine ⟨Z,inferInstance,inferInstance,inferInstance,S,baseOf Z,keepBit Z ∘ k,
    b.cont,b.minimal,b.projection,b.onto,b.respects,b.fibres,fun i => ?_⟩
  have r : D i ⊆ Q (k i) := interior_maximal subset_closure (o i)
  have l : closure (Q (k i)) ⊆ closure (D i) :=
    closure_minimal interior_subset isClosed_closure
  exact ⟨(b.codes (k i)).1,(preimage_mono r).trans (b.codes _).2.1,
    (b.codes (k i)).2.2.trans (preimage_mono l)⟩
end
end Lens

#print axioms Lens.count_regular
#print axioms Lens.display_bound
#print axioms Lens.metric_display
