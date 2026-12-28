import Corners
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

/- Finite words in this model can be copied, including their initial
   position, into a single interval in A. Only the marked positions matter. -/
structure Word (A : Set ℕ) (T : X → X) (f : X → ℝ) : Prop where
  nice : obs f
  letter : ∀ x, f x = 0 ∨ f x = 1
  copy : ∀ x K, ∃ b : ℕ, ∀ i < K, f (T^[i] x) = 1 → b+i ∈ A

def pattern (T : X → X) (f : X → ℝ) (q : κ → ℕ) (x : X) :=
  ∏ j, f (T^[q j] x)

theorem pattern_obs (s : MeasurePreserving T μ μ) (d : obs f) (q : κ → ℕ) :
    obs (pattern T f q) :=
  obs.allprod (w:=fun j x => f (T^[q j] x)) (fun _ => d.shifted s _)

theorem mark_obs (p : Prop) : obs (fun _ : X => bit p) :=
  obs.cons (by rw [abs_of_nonneg (bit_nonneg p)]; exact bit_le _)

theorem Word.read (w : Word A T f) (x : X) (p : Prop) (q : κ → ℕ) (b K : ℕ)
    (h : ∀ i < K, f (T^[i] x) = 1 → b+i ∈ A) (u : ∀ j, q j < K) :
    bit p * pattern T f q x ≤ bit (p ∧ ∀ j, b + q j ∈ A) := by
  by_cases z : p
  · by_cases e : ∀ j, f (T^[q j] x) = 1
    · have a : ∀ j, b + q j ∈ A := fun j => h _ (u j) (e j)
      rw [yes z,yes (And.intro z a)]
      simp [pattern,e]
    push_neg at e
    obtain ⟨j,t⟩ := e
    have d := (w.letter (T^[q j] x)).resolve_right t
    unfold pattern
    rw [Finset.prod_eq_zero (Finset.mem_univ j) d,mul_zero]
    exact bit_nonneg _
  rw [no z,zero_mul]
  exact bit_nonneg _

theorem Word.finite (w : Word A T f) (x : X) (P : ι → Prop)
    (Q : ι → κ → ℕ) :
    ∃ b : ℕ, ∀ i, bit (P i) * pattern T f (Q i) x ≤
      bit (P i ∧ ∀ j, b + Q i j ∈ A) := by
  let q := fun t : ι × κ => Q t.1 t.2
  let M := Finset.univ.sup q
  obtain ⟨b,h⟩ := w.copy x (M+1)
  exact ⟨b,fun i => w.read x _ _ b (M+1) h
    (fun j => Nat.lt_succ_of_le (Finset.le_sup (f:=q) (Finset.mem_univ (i,j))))⟩

theorem common_copy [Nonempty ι] (s : MeasurePreserving T μ μ) (w : Word A T f)
    (P : ι → Prop) (Q : ι → κ → ℕ)
    (h : δ < mean (fun i => bit (P i) * ∫ x, pattern T f (Q i) x ∂μ)) :
    ∃ b : ℕ, δ ≤ mean (fun i => bit (P i ∧ ∀ j, b + Q i j ∈ A)) := by
  let W := fun i x => bit (P i) * pattern T f (Q i) x
  have d : ∀ i, obs (W i) := fun i => (mark_obs _).mul (pattern_obs s w.nice _)
  have h1 : δ < ∫ x, mean (fun i => W i x) ∂μ := by
    rw [int_mean W (fun i => (d i).int _)]
    simpa only [W,integral_mul_left] using h
  by_contra! n
  apply (not_le_of_gt h1)
  apply int_le ((obs.avg d).int _)
  intro x
  obtain ⟨b,u⟩ := w.finite x P Q
  exact (mean_mono u).trans (n b).le

/- The interval in the new direction has the same prescribed length L.
   Its start is chosen only once, after averaging over every old parameter. -/
theorem common_interval [NeZero L] [Nonempty ι] (s : MeasurePreserving T μ μ)
    (w : Word A T f) (P : ι → Prop) (Q : ι → κ → ℕ)
    (h : δ < mean (fun i => bit (P i) * ∫ x, pattern T f (Q i) x ∂μ)) :
    ∃ b : ℕ, δ ≤ mean (fun i => mean (fun t : Fin L =>
      bit (P i ∧ ∀ j, b + t.val + Q i j ∈ A))) := by
  let P' := fun a : ι × Fin L => P a.1
  let Q' := fun (a : ι × Fin L) j => a.2.val + Q a.1 j
  have k : ∀ i (t : Fin L) x, pattern T f (Q' (i,t)) x =
      pattern T f (Q i) (T^[t.val] x) := by
    intro i t x
    unfold pattern
    apply Finset.prod_congr rfl
    intro j _
    dsimp only [Q']
    rw [Nat.add_comm,iterate_add_apply]
  have h1 : δ < mean (fun a => bit (P' a) * ∫ x, pattern T f (Q' a) x ∂μ) := by
    rw [mean_pairs]
    have e : ∀ i (t : Fin L), (∫ x, pattern T f (Q' (i,t)) x ∂μ) =
        ∫ x, pattern T f (Q i) x ∂μ := by
      intro i t
      simp_rw [k]
      exact int_fixed s _ (pattern_obs s w.nice _).1
    simp only [P',e,mean_const]
    exact h
  obtain ⟨b,u⟩ := common_copy s w P' Q' h1
  rw [mean_pairs] at u
  exact ⟨b,by simpa only [P',Q',Nat.add_assoc] using u⟩

end FiniteSums

#print axioms FiniteSums.pattern_obs
#print axioms FiniteSums.mark_obs
#print axioms FiniteSums.Word.read
#print axioms FiniteSums.Word.finite
#print axioms FiniteSums.common_copy
#print axioms FiniteSums.common_interval
