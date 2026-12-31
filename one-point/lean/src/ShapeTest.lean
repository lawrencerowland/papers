import EveryPartReturns
/-! In the clopen problem the comparison can be required to return in the full Hausdorff topology. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X} {x y z : X} {K J U V : Set X}
variable {P : ℕ → Set X} {ε δ : ℝ} {n b t : ℕ}

theorem shape_above (w : IsClosed K) (u : fullShape T K) :
    recursAbove T K := by
  intro V o a
  obtain ⟨r,p,g⟩ := w.isCompact.exists_cthickening_subset_open o a
  apply (u _ p).weaken
  exact fun _ b => ⟨b.1,image_subset_iff.mp (b.2.1.trans
    ((thickening_subset_cthickening _ _).trans g))⟩

theorem any_shape (c : Continuous T) :
    Chorus.found T x U ↔ ∃ K ⊆ U, IsClosed K ∧ fullShape T K ∧ travelsNear T x K := by
  constructor
  · rintro ⟨K,b,h⟩
    obtain ⟨J,d,g⟩ := pare h
    exact ⟨J,d.trans b,g.1.1,returns_shape c g,((moving_test c).mp g.1).2.2⟩
  rintro ⟨K,b,w,v,q⟩
  exact ⟨K,b,travel_carries c w (shape_above w v) q⟩

theorem shape_clopen (c : Continuous T) (o : IsClopen U) :
    Diary T x U ∈ central ↔
      ∃ K ⊆ U, IsClosed K ∧ fullShape T K ∧ travelsNear T x K :=
  (Chorus.target c o).trans (any_shape c)

theorem no_smaller_shape (c : Continuous T) :
    irredundant T x K ↔ IsClosed K ∧ fullShape T K ∧ travelsNear T x K ∧
      ∀ J ⊆ K, IsClosed J → fullShape T J → travelsNear T x J → J = K := by
  constructor
  · intro h
    exact ⟨h.1.1,returns_shape c h,((moving_test c).mp h.1).2.2,
      fun J b w v q => h.2 J b (travel_carries c w (shape_above w v) q)⟩
  rintro ⟨w,v,a,u⟩
  refine ⟨travel_carries c w (shape_above w v) a,fun J b d => ?_⟩
  obtain ⟨S,l,g⟩ := pare d
  have e := u S (l.trans b) g.1.1 (returns_shape c g) ((moving_test c).mp g.1).2.2
  exact Subset.antisymm b (e ▸ l)
end
end Lens

#print axioms Lens.shape_above
#print axioms Lens.any_shape
#print axioms Lens.shape_clopen
#print axioms Lens.no_smaller_shape
