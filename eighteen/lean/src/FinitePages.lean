import TwoSided

/-! Finitely supported masses with a prescribed window. A
simultaneous limit of these finite experiments will give a content. -/
namespace Eighteen
open Classical
noncomputable section
namespace Line
open Set Filter MeasureTheory TopologicalSpace Topology

abbrev Charge := Set World → ℝ

structure Probability (R : Charge) : Prop where
  unit : R univ = 1
  pos : ∀ E, 0 ≤ R E
  mono : ∀ E F, E ⊆ F → R E ≤ R F
  add : ∀ E F, Disjoint E F → R (E ∪ F) = R E + R F
  sub : ∀ E F, R (E ∪ F) ≤ R E + R F

def sample (p : Mass) (i : ℤ) (n : ℕ) : Charge :=
  fun E => total n (fun w => if fill i w ∈ E then p w else 0)

variable {p : Mass} {out inp : Bool → ℝ} {w v : Word} {n m : ℕ} {x : World} {a b : Toss} {i j : ℤ}

theorem concentrate (p : Mass) (w : Word) :
    total w.length (fun v => if v = w then p v else 0) = p w := by
  induction w generalizing p with
  | nil => simp [total]
  | cons a w ih =>
    rw [List.length_cons,total,← ih (fun v => p (a::v))]
    congr 1
    funext v
    obtain ⟨_|_,_|_⟩ := a <;> simp [branches]

theorem finite_page (p : Mass) (i : ℤ) (w : Word) :
    sample p i w.length (cyl i w) = p w := by
  apply Eq.trans _ (concentrate p w)
  have e (v : Word) (l : v.length = w.length) : fill i v ∈ cyl i w ↔ v = w := by
    change page _ _ _ = w ↔ _
    rw [← l,fill_page]
  exact le_antisymm (total.mono _ (fun v l => by simp only [e v l];exact le_rfl))
    (total.mono _ (fun v l => by simp only [e v l];exact le_rfl))

theorem both_sides (h : Law out inp p) (w : Word) : branches p w = p w := by
  have c : inp false + inp true = 1 := by
    have u := h.forget []
    have y := h.fresh [] false
    have z := h.fresh [] true
    simp only [h.unit,List.nil_append,mul_one] at u y z
    linarith
  unfold branches
  linarith [h.fresh w false,h.fresh w true,congrArg (fun s => s * p w) c]

theorem normal (n : ℕ) (h : Law out inp p) : total n p = 1 := by
  induction n with
  | zero => exact h.unit
  | succ n ih => rw [total,show branches p = p from funext (both_sides h),ih]

theorem prob_sample (h : Law out inp p) (i : ℤ) (n : ℕ) :
    Probability (sample p i n) := by
  constructor
  · simp [sample,normal n h]
  · intro E; exact total.pos _ fun w => by split; exacts [h.nonneg _,le_rfl]
  · intro E F m
    apply total.mono
    intro w _
    by_cases u : fill i w ∈ E
    · simp [u,m u]
    · simp only [if_neg u]
      split; exacts [h.nonneg _,le_rfl]
  · intro E F d
    unfold sample
    rw [← total.add]
    congr 1
    funext w
    by_cases y : fill i w ∈ E
    · simp [y,disjoint_left.mp d y]
    · simp [y]
  · intro E F
    unfold sample
    rw [← total.add]
    apply total.mono
    intro w _
    by_cases y : fill i w ∈ E <;> by_cases z : fill i w ∈ F <;>
      simp [y,z,h.nonneg w]

end Line
end
end Eighteen
