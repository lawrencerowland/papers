import AllIntervals
import ExactWait

/-! The exact threshold on the whole two-sided probability space. -/
namespace Eighteen
open Classical
noncomputable section
namespace Line
open Set Filter MeasureTheory
open MeasurableSpace

def Process (d : Bool) (k : ℕ) :=
  ∃ μ : Measure World, IsProbabilityMeasure μ ∧ Stationary μ ∧
    Fresh μ (bias (!d)) ∧ Output μ (bias d) ∧
    (∀ i bs, μ (inputEvent i bs) = ENNReal.ofReal (product (bias (!d)) bs)) ∧
    (∀ᵐ x ∂μ, ∀ i : ℤ, Three agree (page x i k))

theorem bias_pos (d z : Bool) : 0 ≤ bias d z := by
  cases d <;> cases z <;> norm_num [bias,quarter,weight,flip]

theorem process_iff (d : Bool) (k : ℕ) : Process d k ↔ Possible d k := by
  constructor
  · rintro ⟨μ,r,s,f,o,_,b⟩
    letI := r
    exact ⟨masses μ,given_law s (bias_pos _) (bias_pos _) f o,
      (bounded_iff (represents s) _).mpr b⟩
  · rintro ⟨p,h,b⟩
    obtain ⟨μ,r,g⟩ := extension h
    letI := r
    have a : Rep μ p := g
    have f := past_fresh a h (bias_pos _)
    exact ⟨μ,r,invariant a,f,given_output a h,fresh_iid f (bias_pos _),(bounded_iff a _).mp b⟩

theorem exact_process (d : Bool) (k : ℕ) : Process d k ↔ 18 ≤ k :=
  (process_iff d k).trans (exact_wait d k)

theorem impossible (d : Bool) : ¬ Process d 17 := by
  rw [exact_process];decide

theorem achievable (d : Bool) : Process d 18 := (exact_process d 18).mpr le_rfl

end Line
end
end Eighteen
