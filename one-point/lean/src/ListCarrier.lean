import OneBranch
import Mathlib.Topology.MetricSpace.Thickening
/-! In a compact metric space a carrying set can be specified by a dense sequence. Its required simultaneous returns give a Borel condition on the sequence. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {P X : Type} [TopologicalSpace P] {S : Set (P × Album)}
variable {n m i k : ℕ} {H J : Album} {D : Shade}
open MeasureTheory Metric

theorem enumerate [TopologicalSpace X] [SecondCountableTopology X] {K : Set X}
    (c : IsClosed K) (h : K.Nonempty) : ∃ y : ℕ → X, closure (range y) = K := by
  letI : Nonempty K := h.to_subtype
  obtain ⟨y,d⟩ := exists_dense_seq K
  refine ⟨Subtype.val ∘ y,Subset.antisymm ?_ ?_⟩
  · exact closure_minimal (range_subset_iff.mpr fun i => (y i).property) c
  · intro x b
    rw [range_comp]
    exact image_closure_subset_closure_image continuous_subtype_val
      (mem_image_of_mem _ (show (⟨x,b⟩ : K) ∈ closure (range y) from d _))

theorem whole_album : ∃ H : Album, spanOf H = univ := by
  obtain ⟨h,d⟩ := exists_dense_seq Hue
  exact ⟨h,d.closure_range⟩

theorem digits_iff {x : Hue} :
    x ∈ spanOf H ↔ ∀ n, ∃ j, take n (H j) = take n x := by
  constructor
  · intro b n
    have o := (isOpen_discrete ({take n x} : Set (Chips n))).preimage (take_cont _)
    obtain ⟨_,u,j,rfl⟩ := mem_closure_iff.mp b _ o rfl
    exact ⟨j,u⟩
  · intro w
    apply all_digits (show IsClosed (spanOf H) from isClosed_closure)
    intro n
    obtain ⟨j,b⟩ := w n
    exact ⟨_,begins _ j,b⟩

variable [MetricSpace X] {T : X → X} {L : Set X} {c : X → Hue} {x : X} {y : ℕ → X}

def nearList (n : ℕ) (y : ℕ → X) (x : X) := ∃ j, dist x (y j) < 1 / ((n:ℝ)+1)
def returnsTogether (T : X → X) (x : X) (y : ℕ → X) :=
  ∀ n, Often (fun t => 0 < t ∧ nearList n y (T^[t] x) ∧ ∀ i, nearList n y (T^[t] (y i)))

theorem list_near :
    nearList n y x ↔ x ∈ thickening (1 / ((n:ℝ)+1)) (closure (range y)) := by
  rw [thickening_closure,mem_thickening_iff]
  constructor
  · rintro ⟨j,e⟩
    exact ⟨_,mem_range_self j,e⟩
  · rintro ⟨_,⟨j,rfl⟩,e⟩
    exact ⟨j,e⟩

theorem same_time [CompactSpace X] (v : Continuous T) :
    Chorus.carries T x (closure (range y)) ↔ returnsTogether T x y := by
  constructor
  · intro b n
    have l : (0:ℝ) < 1 / ((n:ℝ)+1) := by positivity
    apply (b.2.2 _ isOpen_thickening (self_subset_thickening l _)).weaken
    exact fun t h => ⟨h.1,list_near.mpr h.2.1,
      fun i => list_near.mpr (h.2.2 _ (subset_closure (mem_range_self i)))⟩
  · intro b
    refine ⟨isClosed_closure,(range_nonempty y).mono subset_closure,fun U o h => ?_⟩
    obtain ⟨δ,p,q⟩ := isClosed_closure.isCompact.exists_cthickening_subset_open o h
    obtain ⟨n,g⟩ := exists_nat_one_div_lt p
    have e (z : X) (a : nearList n y z) : z ∈ cthickening δ (closure (range y)) :=
      cthickening_mono g.le _ (thickening_subset_cthickening _ _ (list_near.mp a))
    apply (b n).weaken
    rintro t ⟨w,l,f⟩
    have d : closure (range y) ⊆ T^[t] ⁻¹' cthickening δ (closure (range y)) :=
      closure_minimal (range_subset_iff.mpr fun i => e _ (f i))
        (isClosed_cthickening.preimage (v.iterate t))
    exact ⟨w,q (e _ l),fun _ h => q (d h)⟩
end
end Lens

#print axioms Lens.enumerate
#print axioms Lens.whole_album
#print axioms Lens.digits_iff
#print axioms Lens.list_near
#print axioms Lens.same_time
