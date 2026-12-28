import Gate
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
variable {G : Set (Set ℕ)} {α : Type*} [Fintype α]

/- The external finite-factor input is split into two statements.
   (i) A mark can make conditional risk arbitrarily small.
   (ii) Every such mark has a lower return bound for every finite list
   of times, provided each time separately is zero or belongs to D.
   Both properties concern the projected function g, not the word f. -/
def returns (G : Set (Set ℕ)) (μ : Measure X) (T : X → X) (k : X → ℝ) :=
  ∀ n : ℕ, ∃ D ∈ G, ∃ b : ℝ, 0 < b ∧ ∀ q : Fin n → ℕ, (∀ j, q j = 0 ∨ q j ∈ D) →
    b ≤ ∫ x, pattern T k q x ∂μ

def stages (G : Set (Set ℕ)) (μ : Measure X) (T : X → X) (g : X → ℝ) :=
  ∀ a : ℝ, 0 < a → 0 < (∫ x, high g a x ∂μ) → ∀ ε : ℝ, 0 < ε →
    ∃ k d, Gate μ T g a ε k d ∧ returns G μ T k

theorem reindex_pattern (e : ι ≃ κ) (T : X → X) (f : X → ℝ) (q : κ → ℕ) :
    pattern T f (q ∘ e) = pattern T f q := by
  funext x
  exact Equiv.prod_comp e (fun i => f (T^[q i] x))

theorem stages.lower [Nonempty α] (p : stages G μ T g) (s : MeasurePreserving T μ μ)
    (w : posObs g) (t : 0 < ∫ x, g x ∂μ) :
    ∃ D ∈ G, ∃ b : ℝ, 0 < b ∧ ∀ q : α → ℕ, (∀ j, q j = 0 ∨ q j ∈ D) →
      b ≤ ∫ x, pattern T g q x ∂μ := by
  obtain ⟨a,z,h⟩ := level w.1 t
  have m : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  let ε := (1/2:ℝ) / Fintype.card α
  have b : 0 < ε := div_pos (by norm_num) m
  have e : (Fintype.card α : ℝ) * ε ≤ 1/2 := (mul_div_cancel₀ _ m.ne').le
  obtain ⟨k,d,y,o⟩ := p a z h ε b
  obtain ⟨D,u,c,v,l⟩ := o (Fintype.card α)
  refine ⟨D,u,a ^ Fintype.card α * (c/2),by positivity,fun q r => ?_⟩
  let i := (Fintype.equivFin α).symm
  have j := y.lower s w z (q ∘ i) e
  rw [reindex_pattern i T g q] at j
  exact le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (l (q ∘ i) (fun n => r (i n))) (by norm_num))
    (pow_nonneg z.le _)) j

theorem stages.cube (p : stages G μ T g) (s : MeasurePreserving T μ μ)
    (w : posObs g) (t : 0 < ∫ x, g x ∂μ) (r : ℕ) :
    ∃ D ∈ G, ∃ b : ℝ, 0 < b ∧ ∀ v : Vec r, fs D v →
      b ≤ corr μ T (fun _ => g) v := by
  obtain ⟨D,u,c,v,l⟩ := p.lower (α:=Pick r) s w t
  refine ⟨D,u,c,v,fun y hy => l (total y) (fun e => ?_)⟩
  by_cases j : e = empty r
  · exact Or.inl (j ▸ empty_total y)
  exact Or.inr (hy e j)

end FiniteSums

#print axioms FiniteSums.reindex_pattern
#print axioms FiniteSums.stages.lower
#print axioms FiniteSums.stages.cube
