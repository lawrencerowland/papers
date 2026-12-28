import BudgetWidth.Sweep
/-! What a fixed number of exact readings can guarantee when distinct
labels may have the same measured data and independent resource errors. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace BudgetWidth

variable {X : Type*} {p : ℕ} {d h e : X → ℝ} {M R b : ℝ}

abbrev Copies (X : Type*) (p : ℕ) := X × Fin (p+1)

def Compatible (h e : X → ℝ) (A : Finset (Copies X p)) (r g : Copies X p → ℝ) : Prop :=
  Within (h ∘ Prod.fst) (e ∘ Prod.fst) g ∧ ∀ z ∈ A, g z = r z

def After (d h e : X → ℝ) (A : Finset (Copies X p)) (r : Copies X p → ℝ)
    (R b : ℝ) : Prop :=
  ∃ z, ∀ g, Compatible h e A r g →
    g z ≤ b ∧ ∀ y, g y ≤ b → d z.1 ≤ R*d y.1

def high (h e : X → ℝ) (z : Copies X p) := h z.1 + e z.1

theorem unused (A : Finset (Copies X p)) (ha : A.card ≤ p) :
    ∃ j : Fin (p+1), ∀ x : X, (x,j) ∉ A := by
  classical
  by_contra! bad
  have hsub : Finset.univ ⊆ A.image Prod.snd := by
    intro j _
    obtain ⟨x,hx⟩ := bad j
    exact Finset.mem_image.mpr ⟨(x,j),hx,rfl⟩
  have hh := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ha)
  simp at hh

theorem available (he : ∀ x, 0 ≤ e x) (A : Finset (Copies X p)) :
    Compatible h e A (high h e) (high h e) := by
  refine ⟨fun z => ⟨?_,le_rfl⟩,fun _ _ => rfl⟩
  simp only [Function.comp_apply,high]
  linarith [he z.1]

theorem keeps (he : ∀ x, 0 ≤ e x) (A : Finset (Copies X p)) (r : Copies X p → ℝ)
    (cert : Works d h e R b) : After d h e A r R b := by
  obtain ⟨x,hx,hc⟩ := (all_iff he).mp cert
  exact ⟨(x,0),fun g hg => ⟨(hg.1 _).2.trans hx,
    fun y hy => hc y.1 ((hg.1 y).1.trans hy)⟩⟩

theorem no_gain (he : ∀ x, 0 ≤ e x) (A : Finset (Copies X p)) (ha : A.card ≤ p) :
    After d h e A (high h e) R b ↔ Works d h e R b := by
  classical
  refine ⟨?_,keeps he A _⟩
  rintro ⟨z,hz⟩
  obtain ⟨j,hj⟩ := unused A ha
  let prices : Copies X p → ℝ := fun y =>
    if y.2 = j then h y.1 - e y.1 else high h e y
  have low : Compatible h e A (high h e) prices := by
    constructor
    · intro y
      simp only [Function.comp_apply,prices,high]
      split <;> constructor <;> linarith [he y.1]
    · rintro ⟨x,i⟩ hi
      have ne : i ≠ j := by rintro rfl; exact hj x hi
      simp [prices,ne]
  refine (all_iff he).mpr ⟨z.1,(hz _ (available he A)).1,fun y hy => ?_⟩
  exact (hz _ low).2 (y,j) (by simpa [prices] using hy)

/-- Budgets are counted using the original eligibility test, before readings. -/
def remaining (d h e : X → ℝ) (A : Finset (Copies X p)) (r : Copies X p → ℝ)
    (M R : ℝ) : Set ℝ :=
  {b | (∃ x, d x ≤ M ∧ h x + e x ≤ b) ∧ ¬After d h e A r R b}

theorem policy (he : ∀ x, 0 ≤ e x) (P : (Copies X p → ℝ) → Finset (Copies X p))
    (bound : ∀ r, (P r).card ≤ p) (d h : X → ℝ) (M R : ℝ) :
    IsGreatest {E | ∃ r, Within (h ∘ Prod.fst) (e ∘ Prod.fst) r ∧
      remaining d h e (P r) r M R = E} (fixed d h e M R) := by
  constructor
  · refine ⟨high h e,(available he (P (high h e))).1,?_⟩
    ext b
    exact and_congr_right fun _ => not_congr (no_gain he _ (bound _))
  rintro _ ⟨r,_,rfl⟩ b ⟨hb,hn⟩
  exact ⟨hb,fun ok => hn (keeps he _ r ok)⟩

end BudgetWidth
