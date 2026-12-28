import BudgetWidth.Linear
import BudgetWidth.Copies

/-! Statements with quantifiers visible. The regression script checks these
against the proofs and tests deliberately altered conclusions. -/
noncomputable section
open BudgetWidth Set MeasureTheory
open scoped ENNReal
namespace Paper

variable {X Ω : Type*} {m M R v α b : ℝ} {k : ℕ} {w a η : ℝ → ℝ}

theorem universal (d t : X → ℝ) (c : Ω → X → ℝ)
    (hm : 0 < m) (hr : 1 < R) (hv : 0 ≤ v) (hw : Monotone w) (h0 : 0 ≤ w m)
    (lo : m*R^k < M) (hi : M ≤ m*R^(k+1))
    (hd : ∀ x, m ≤ d x)
    (head : ∀ x, d x ≤ M → ∀ s, c s x ≤ t x + v)
    (span : ∀ x, d x ≤ M → ∀ s z, c s x ≤ c z x + w (d x)) :
    let E : Set ℝ := {b | (∃ x, d x ≤ M ∧ t x ≤ b) ∧
      ¬∃ x, ∀ s, c s x ≤ b ∧ ∀ y, c s y ≤ b → d x ≤ R*d y}
    volume E ≠ ∞ ∧ volume.real E ≤
      v + ∑ j ∈ Finset.range k, Function.leftLim w (M/R^(j+1)) :=
  upper (F:=⟨d,c,t⟩) ⟨hd,head,span⟩ hm hr hv hw h0 lo hi

theorem two_states (hm : 0 < m) (hr : 1 < R)
    (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) (hw : Monotone w)
    (h0 : 0 ≤ w m) (hv : 0 ≤ a M)
    (ha : ∀ x, m ≤ x → x ≤ M → a x ≤ a M) :
    IsLUB (twoStateWidths w a m M R k)
      (a M + ∑ j ∈ Finset.range k, Function.leftLim w (M/R^(j+1))) :=
  sharp ⟨hw,h0,hv,ha⟩ hm hr lo hi

theorem survey (d f e : X → ℝ) (he : ∀ x, 0 ≤ e x) :
    (∃ h, Within f e h ∧ ¬Works d h e R b) ↔
    ¬Works d f (fun x => 2 * e x) R b :=
  sweep_iff he

theorem fixed_upper (d c : X → ℝ) (hd : ∀ x, m ≤ d x)
    (hm : 0 < m) (hr : 1 < R) (hη : Monotone η) (h0 : 0 ≤ η m)
    (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) :
    volume (fixed d c (η ∘ d) M R) ≠ ∞ ∧
    volume.real (fixed d c (η ∘ d) M R) ≤ limit (twice η) 0 M R k :=
  fixed_bound hd hm hr hη h0 lo hi

theorem varying_upper (d c : X → ℝ) (hd : ∀ x, m ≤ d x)
    (hm : 0 < m) (hr : 1 < R) (hη : Monotone η) (h0 : 0 ≤ η m)
    (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) :
    volume (varying d c (η ∘ d) M R) ≠ ∞ ∧
    volume.real (varying d c (η ∘ d) M R) ≤ limit (twice (twice η)) (twice η M) M R k :=
  varying_bound hd hm hr hη h0 lo hi

theorem fixed_optimal (hm : 0 < m) (hr : 1 < R) (hη : Monotone η) (h0 : 0 ≤ η m)
    (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) :
    IsLUB (widths (k:=k) fixed η m M R) (limit (twice η) 0 M R k) :=
  fixed_sharp hm hr hη h0 lo hi

theorem varying_optimal (hm : 0 < m) (hr : 1 < R) (hη : Monotone η) (h0 : 0 ≤ η m)
    (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) :
    IsLUB (widths (k:=k) varying η m M R) (limit (twice (twice η)) (twice η M) M R k) :=
  varying_sharp hm hr hη h0 lo hi

theorem fixed_linear (hm : 0 < m) (hr : 1 < R) (ha : 0 ≤ α)
    (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) :
    IsLUB (widths (k:=k) fixed (fun x => α*x) m M R)
      (2*α*((M-M/R^k)/(R-1))) :=
  linear_fixed hm hr ha lo hi

theorem varying_linear (hm : 0 < m) (hr : 1 < R) (ha : 0 ≤ α)
    (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) :
    IsLUB (widths (k:=k) varying (fun x => α*x) m M R)
      (2*α*M + 4*α*((M-M/R^k)/(R-1))) :=
  linear_varying hm hr ha lo hi

theorem repeated (p : ℕ) (d h e : X → ℝ) (he : ∀ x, 0 ≤ e x)
    (P : (Copies X p → ℝ) → Finset (Copies X p)) (bound : ∀ r, (P r).card ≤ p) :
    IsGreatest {E | ∃ r, Within (h ∘ Prod.fst) (e ∘ Prod.fst) r ∧
      remaining d h e (P r) r M R = E} (fixed d h e M R) :=
  policy he P bound d h M R

end Paper
