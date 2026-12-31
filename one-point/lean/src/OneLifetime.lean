import AvoidObservers
import SecondStart
import FirstDoor
/-! One possible date, common to all controls, for each start in the entire machine. Even this exception can be hidden from any prescribed countable survey. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {x y : Tape} {t n i j : ℕ} {b l : Word} {z w : Hue} {r : ℕ → ℕ}

theorem watch_null (b : Word) (μ : Measure Tape) [IsFiniteMeasure μ] (m : MeasurePreserving nextBit μ μ) :
    μ (watchList b) = 0 := by
  have d : Pairwise (Disjoint on fun t : ℕ => nextBit^[t] ⁻¹' (appointment b)) := by
    intro i j e
    exact Set.disjoint_left.mpr fun x a c => e (one_watch b x a c)
  rw [watchList,measure_iUnion d fun i =>
    ((appointment_closed b).preimage (continuous_next.iterate i)).measurableSet]
  simp_rw [fun t => (m.iterate t).measure_preimage (appointment_closed b).measurableSet]
  by_cases w : μ (appointment b) = 0
  · simp [w]
  · have h := measure_ne_top μ (watchList b)
    rw [watchList,measure_iUnion d fun i =>
      ((appointment_closed b).preimage (continuous_next.iterate i)).measurableSet] at h
    simp_rw [fun t => (m.iterate t).measure_preimage (appointment_closed b).measurableSet] at h
    exact (h (ENNReal.tsum_const_eq_top_of_ne_zero w)).elim

theorem common_outside (b : Word) : Dense (watchList b)ᶜ ∧ IsGδ (watchList b)ᶜ := by
  constructor
  · intro x
    apply mem_closure_iff.mpr
    intro V o a
    obtain ⟨t,h,u⟩ := tape_minimal origin _ o ⟨x,a⟩
    refine ⟨_,u,fun v => ?_⟩
    obtain ⟨n,d⟩ := mem_iUnion.mp v
    apply board_skips b (mem_range_self allGraph) (show 0 < n+t by omega)
    rw [iterate_add_apply]
    exact d
  rw [watchList,compl_iUnion]
  exact IsGδ.iInter fun i => (((appointment_closed b).preimage
    (continuous_next.iterate i)).isOpen_compl).isGδ

def oneLifetime (O : Hue → Set Tape) (V : Hue → Hue → Set Tape)
    (E : Set Tape) (μ : ℕ → Measure Tape) :=
  ∃ F : Set Tape, IsClosed F ∧ transverse nextBit F ∧
    (∀ z w, O z \ V z w ⊆ F) ∧ (∀ x ∈ board, ∀ t : ℕ, 0 < t → nextBit^[t] x ∉ F) ∧
    let N := ⋃ t : ℕ, nextBit^[t] ⁻¹' F
    Dense Nᶜ ∧ IsGδ Nᶜ ∧ (∀ x ∈ E, x ∉ N) ∧ (∀ i, μ i N = 0) ∧
    (∀ v : Measure Tape, IsFiniteMeasure v → MeasurePreserving nextBit v v → v N = 0)

theorem one_lifetime (μ : ℕ → Measure Tape) [∀ i, SFinite (μ i)] (E : Set Tape) (d : E.Countable) :
    ∃ (O : Hue → Set Tape) (V : Hue → Hue → Set Tape), sameEvidence O ∧ allDials O ∧
      allPricesAtDial O ∧ secondEvidence O V ∧ allSecond V ∧ oneLifetime O V E μ ∧
      (∀ x z, Diary nextBit x (O z) ∈ central ↔ compactEntry nextBit x (O z)) := by
  obtain ⟨r,g⟩ := wide_clock
  obtain ⟨b,k,s⟩ := unobserved μ E d
  refine ⟨_,_,same_dial g,exact_dial g,exact_dial_prices g,comparable b g,exactly_second b g,
    ⟨_,appointment_closed b,one_appointment b,?_,fun _ h _ => board_skips b h,
      (common_outside b).1,(common_outside b).2,s,k,fun v _ p => watch_null b v p⟩,
    fun x z => first_door g z x⟩
  rintro z w y ⟨h,v⟩
  by_contra a
  exact v ⟨h,Or.inl (fun l => a l.2.2.2)⟩
end
end Lens

#print axioms Lens.watch_null
#print axioms Lens.common_outside
#print axioms Lens.one_lifetime
