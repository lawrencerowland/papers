import Offsets
import CommonDay
open Function Set
open scoped BigOperators Classical
noncomputable section
namespace FiniteSums
variable {I J K X Y : Type} [Fintype I] [Fintype J] [Fintype K]
variable [AddCommMonoid X] [AddCommMonoid Y]
variable {P Q : X → Prop} {r m n k : ℕ} {A B : Set ℕ} {δ ε : ℝ}
variable {p q : X → ℤ} {f : I → X → ℤ} {G : Tests}
open MeasureTheory
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
variable {T : W → W} {l : W → ℝ} {u : I → ℤ} {a : ℝ}

/- The model uses forward time. Each signed list can be normalized
   separately for integration. The word copied back into A has to work
   for the *whole sample* at one common origin. -/
def allowance (u : I → ℤ) := Finset.univ.sup (fun i => (u i).natAbs)
def forwardTimes (u : I → ℤ) (i : I) := ((allowance u : ℤ) + u i).toNat

theorem forwardTimes.value (i : I) :
    (forwardTimes u i : ℤ) = (allowance u : ℤ) + u i := by
  have b : (u i).natAbs ≤ allowance u :=
    Finset.le_sup (f:=fun i => (u i).natAbs) (Finset.mem_univ i)
  unfold forwardTimes
  apply Int.toNat_of_nonneg
  omega

def score (μ : Measure W) (T : W → W) (l : W → ℝ) (u : I → ℤ) :=
  ∫ x, pattern T l (forwardTimes u) x ∂μ

def padded (b h : ℕ) (u : I → ℤ) (i : I) := h + (b - allowance u) + forwardTimes u i

theorem padded.value (d : allowance u ≤ k) (i : I) :
    (padded k n u i : ℤ) = k + (n:ℤ) + u i := by
  unfold padded
  have h := forwardTimes.value (u:=u) i
  omega

theorem padded.score_eq (s : MeasurePreserving T μ μ) (w : Word A T l)
    (k n : ℕ) : (∫ x, pattern T l (padded k n u) x ∂μ) = score μ T l u := by
  have d : ∀ x, pattern T l (padded k n u) x =
      pattern T l (forwardTimes u) (T^[n + (k - allowance u)] x) := by
    intro x
    apply Finset.prod_congr rfl
    intro i _
    unfold padded
    rw [Nat.add_comm,iterate_add_apply]
  simp_rw [d]
  exact int_fixed s _ (pattern_obs s w.nice _).1

theorem signed_copy [Nonempty J] (s : MeasurePreserving T μ μ) (w : Word A T l)
    (R : J → Prop) (v : J → I → ℤ) (h : J → ℕ)
    (d : δ < mean (fun j => bit (R j) * score μ T l (v j))) :
    ∃ b : ℕ, δ ≤ mean (fun j => bit (R j ∧ ∀ i, readAt A ((b:ℤ) + h j + v j i))) := by
  let k := Finset.univ.sup (fun j => allowance (v j))
  let H := fun j => padded k (h j) (v j)
  have a : δ < mean (fun j => bit (R j) * ∫ x, pattern T l (H j) x ∂μ) := by
    simpa only [H,padded.score_eq s w] using d
  obtain ⟨b,t⟩ := common_copy s w R H a
  refine ⟨b+k,t.trans (mean_mono fun j => bit_mono ?_)⟩
  rintro ⟨r,z⟩
  refine ⟨r,fun i => ⟨_,z i,?_⟩⟩
  have u : allowance (v j) ≤ k := Finset.le_sup
    (f:=fun j => allowance (v j)) (Finset.mem_univ j)
  simp only [H,Nat.cast_add,padded.value u,add_assoc]


end FiniteSums

#print axioms FiniteSums.forwardTimes.value
#print axioms FiniteSums.padded.value
#print axioms FiniteSums.padded.score_eq
#print axioms FiniteSums.signed_copy
