import UniqueAppointment
import ExceptionalPatch
/-! Choose the exceptional set after any countable survey and any countable list of sampling laws have been specified. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {x y : Tape} {t n i j : ℕ} {b l : Word} {z w : Hue} {r : ℕ → ℕ}

def watchList (b : Word) := ⋃ t : ℕ, nextBit^[t] ⁻¹' appointment b

def watchName (x : Tape) : Word :=
  fun i => decide (phaseScreen x (watchIndex 0 i) = 1)

theorem watch_name (a : x ∈ appointment b) : watchName x = b := by
  funext i
  have e := (a 0 i).1
  simp only [watchName,e,watchValue,if_pos rfl]
  cases (b i) <;> simp

theorem count_watches (μ : Measure Tape) [SFinite μ] (t : ℕ) :
    {b : Word | 0 < μ (nextBit^[t] ⁻¹' appointment b)}.Countable := by
  refine Measure.countable_meas_pos_of_disjoint_iUnion
    (fun b => ((appointment_closed b).preimage (continuous_next.iterate t)).measurableSet) ?_
  intro a b d
  apply Set.disjoint_left.mpr
  intro y l h
  exact d ((watch_name l).symm.trans (watch_name h))

theorem unobserved (μ : ℕ → Measure Tape) [∀ i, SFinite (μ i)]
    (E : Set Tape) (d : E.Countable) :
    ∃ b, (∀ i, μ i (watchList b) = 0) ∧ ∀ x ∈ E, x ∉ watchList b := by
  have c := countable_iUnion fun i => countable_iUnion fun t => count_watches (μ i) t
  have s := countable_iUnion fun t : ℕ => d.image (watchName ∘ nextBit^[t])
  obtain ⟨b,h⟩ := beyond_countable (c.union s)
  refine ⟨b,fun i => measure_iUnion_null fun t => ?_,?_⟩
  · exact le_antisymm (le_of_not_gt fun e => h (Or.inl (mem_iUnion₂.mpr ⟨i,t,e⟩))) (zero_le _)
  intro x a r
  obtain ⟨n,v⟩ := mem_iUnion.mp r
  exact h (Or.inr (mem_iUnion.mpr ⟨n,x,a,watch_name v⟩))

theorem one_watch (b : Word) (x : Tape) : {t : ℕ | nextBit^[t] x ∈ appointment b}.Subsingleton := by
  have w (i j : ℕ) (g : nextBit^[i] x ∈ appointment b) (a : nextBit^[j] x ∈ appointment b) :
      j ≤ i := by
    by_contra! h
    apply one_appointment b g (j-i) (Nat.sub_pos_of_lt h)
    rw [←iterate_add_apply,Nat.sub_add_cancel h.le]
    exact a
  exact fun {i} g {j} a => le_antisymm (w j i a g) (w i j g a)
end
end Lens

#print axioms Lens.watch_name
#print axioms Lens.count_watches
#print axioms Lens.unobserved
#print axioms Lens.one_watch
