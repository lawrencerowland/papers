import Translate
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Pi
open Function Set
open scoped BigOperators Classical
noncomputable section
namespace FiniteSums
variable {I J K X Y : Type} [Fintype I] [Fintype J] [Fintype K]
variable [AddCommMonoid X] [AddCommMonoid Y]
variable {P Q : X → Prop} {r m n k : ℕ} {A B : Set ℕ} {δ ε : ℝ}

/- The parameter space is allowed to have arbitrary finite dimension. -/
def piles (P : X → Prop) (v : I → X) :=
  ∀ s : Finset I, s.Nonempty → P (∑ i ∈ s, v i)

def manySums (P : X → Prop) := ∀ (I : Type) [Fintype I] [Nonempty I],
  often (piles (I:=I) P)

theorem manySums.often (w : manySums P) : FiniteSums.often P :=
  (w Unit).push (fun v => v ()) (fun _ _ => rfl) (fun y => ⟨fun _ => y,rfl⟩)
    (fun v p => by simpa using p {()} (Finset.singleton_nonempty _))

theorem manySums.mono (w : manySums P) (d : ∀ x, P x → Q x) : manySums Q := by
  intro I _ _
  exact (w I).mono (fun v p s e => d _ (p s e))

theorem manySums.test [Nonempty I] (w : manySums P) : manySums (piles (I:=I) P) := by
  intro J _ _
  apply (w (J × I)).push (Equiv.curry J I X) (fun _ _ => rfl) (Equiv.curry J I X).surjective
  intro z t s e f b
  have d := t (s ×ˢ f) (e.product b)
  rw [Finset.sum_product,Finset.sum_comm] at d
  simpa only [Finset.sum_apply] using d

theorem fold_onto {s : Finset I} (d : s.Nonempty) :
    Surjective (fun v : I → X => ∑ i ∈ s, v i) := by
  obtain ⟨i,h⟩ := d
  exact fun x => ⟨(fun j => if i = j then x else 0),by simp [Finset.sum_ite_eq,h]⟩

theorem pile_pick {v : Vec r} : piles (fun n => n ∈ A) v ↔ fs A v := by
  constructor
  · intro p e b
    obtain ⟨i,h⟩ := active b
    simpa only [Finset.sum_filter,total] using
      p (Finset.univ.filter (fun j => e j = true)) ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  intro p s b
  let e := fun i => decide (i ∈ s)
  have u : e ≠ empty r := by
    obtain ⟨i,h⟩ := b
    intro t
    simpa [e,h,empty] using congrFun t i
  have d := p _ u
  simpa only [total,e,decide_eq_true_eq,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter] using d


end FiniteSums

#print axioms FiniteSums.manySums.often
#print axioms FiniteSums.manySums.mono
#print axioms FiniteSums.manySums.test
#print axioms FiniteSums.fold_onto
#print axioms FiniteSums.pile_pick
