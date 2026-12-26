import Water.SixHidden

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.LocalView
open Paired Paired.Sard

open Last SixCases
open Thread (finiteAt)
open Together (both)

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! A deterministic instrument may store any state and choose its
next coordinate using the whole previous response, with no constraint
of computability. On a stop, run returns the output. The step bound
will only be chosen after the instrument has stopped on reference. -/

abbrev Reply := ℝ → ℝ ×
  ((n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => Plane) ℝ)

def response (f : Plane → ℝ) (x : ℝ) : Reply :=
  fun y => (f (x,y),fun n => iteratedFDeriv ℝ n f (x,y))

theorem reply_eq {f g : Plane → ℝ} (h : transect f g x) : response f x = response g x := by
  funext y
  exact Prod.ext (h y).1 (funext (h y).2)

abbrev Instrument (State Out : Type) := State → Out ⊕ (ℝ × (Reply → State))

variable {State Out : Type} (M : Instrument State Out)

def run (f : Plane → ℝ) : ℕ → State → Option Out
  | 0,_ => none
  | n+1,s => match M s with
    | .inl o => some o
    | .inr (x,k) => run f n (k (response f x))

theorem tested (n : ℕ) (s : State) :
    ∃ A : Finset ℝ, ∀ f, (∀ x ∈ A, transect f reference x) →
      run M f n s = run M reference n s := by
  classical
  induction n generalizing s with
  | zero => exact ⟨∅,fun _ _ => rfl⟩
  | succ n ih =>
    cases h : M s with
    | inl o => exact ⟨∅,fun _ _ => by simp [run,h]⟩
    | inr q =>
      obtain ⟨x,k⟩ := q
      obtain ⟨A,ha⟩ := ih (k (response reference x))
      refine ⟨insert x A,fun f hf => ?_⟩
      simp only [Finset.forall_mem_insert] at hf
      simp only [run,h,reply_eq hf.1]
      exact ha f hf.2

theorem cannot_decide {n : ℕ} {s : State} {o : Out}
    (stopped : run M reference n s = some o) (hd : 0 < d) :
    ∃ H : ℝ → Plane → ℝ, H 99 = reference ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => H p.1 p.2) ∧
      (∀ u, faithful (H u) ∧ run M (H u) n s = some o ∧
        ∀ p, |H u p-reference p| < d) ∧
      ∀ C F D J : Prop, possible C F D J ↔
        ∃ u ∈ Icc (97:ℝ) 100, answers (H u) C F D J := by
  obtain ⟨A,ha⟩ := tested M n s
  obtain ⟨H,he,hs,ht,hall⟩ := any_lines A hd
  exact ⟨H,he,hs,fun u => ⟨(ht u).1,(ha _ (ht u).2.1).trans stopped,(ht u).2.2⟩,hall⟩

end Water.LocalView
