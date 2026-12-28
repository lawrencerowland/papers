import BoxStep
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {A B D C : Set ℕ} {a b c u v ε δ : ℝ}
open scoped Classical
open Filter MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {T : X → X} {f g : X → ℝ}

open Topology
/- Standard Host--Kra input, in real normalization. The field u k denotes
   U^(k+1). No characteristic factor estimate in box density is assumed. -/
structure HK (μ : Measure X) (T : X → X) where
  u : ℕ → (X → ℝ) → ℝ
  nonneg : ∀ k f, obs f → 0 ≤ u k f
  first : ∀ f, obs f → u 0 f = |∫ x, f x ∂μ|
  law : ∀ k f, obs f → Tendsto
    (fun H : ℕ => mean (fun i : Fin H => mean (fun j : Fin H =>
      (u k (dbl T i.val j.val f)) ^ (2^(k+1)))))
    atTop (𝓝 ((u (k+1) f) ^ (2^(k+2))))

theorem mean_power [Nonempty ι] (w : ι → ℝ) (p : ∀ i, 0 ≤ w i) (k : ℕ) :
    mean w ^ (2^k) ≤ mean (fun i => (w i) ^ (2^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ (2:ℕ), pow_mul]
    exact (pow_le_pow_left (pow_nonneg (mean_nonneg p) _) ih 2).trans (mean_sq _)

theorem HK.window (a : HK μ T) (s : MeasurePreserving T μ μ)
    (d : obs f) (k : ℕ) (p : 0 < δ) :
    ∃ H : ℕ, 0 < H ∧ mean (fun i : Fin H => mean (fun j : Fin H =>
      a.u k (dbl T i.val j.val f))) ≤ (a.u (k+1) f)^2 + δ := by
  let z := a.u (k+1) f
  let n := 2^(k+1)
  let b := z^2 + δ
  have n0 : n ≠ 0 := by dsimp only [n]; positivity
  have l : z^(2^(k+2)) < b^n := by
    rw [show (2:ℕ)^(k+2) = 2*n by simp [n,pow_succ,mul_comm],pow_mul]
    exact pow_lt_pow_left (lt_add_of_pos_right _ p) (sq_nonneg _) n0
  have h := (a.law k f d).eventually (gt_mem_nhds l)
  obtain ⟨H,e,q⟩ := (h.and (eventually_gt_atTop 0)).exists
  letI : NeZero H := ⟨q.ne'⟩
  let w := fun ij : Fin H × Fin H => a.u k (dbl T ij.1.val ij.2.val f)
  have w0 : ∀ ij, 0 ≤ w ij := fun _ => a.nonneg _ _ (d.doubled s _ _)
  have t := mean_power w w0 (k+1)
  rw [mean_pairs,mean_pairs (fun i => (w i)^n)] at t
  refine ⟨H,q,?_⟩
  apply (pow_le_pow_iff_left _ (show 0 ≤ b from add_nonneg (sq_nonneg _) p.le) n0).mp
  · exact t.trans (le_of_lt e)
  exact mean_nonneg fun _ => mean_nonneg fun _ => a.nonneg _ _ (d.doubled s _ _)

end FiniteSums

#print axioms FiniteSums.mean_power
#print axioms FiniteSums.HK.window
