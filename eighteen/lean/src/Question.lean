import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stationary cylinder probabilities. Each list records consecutive
sites, most recent first. A toss is (output,input). -/
namespace Eighteen
open Classical
noncomputable section

abbrev Toss := Bool × Bool
abbrev Word := List Toss
abbrev Mass := Word → ℝ

def weight (b : Bool) : ℝ := if b then 1 else 3
def quarter (b : Bool) : ℝ := weight b / 4
def flip (d b : Bool) := if d then !b else b
def bias (d b : Bool) := quarter (flip d b)

def product (q : Bool → ℝ) : List Bool → ℝ
  | [] => 1
  | x :: xs => q x * product q xs

/-- Sum over every input string with the specified output string. -/
def marginal : List Bool → Mass → ℝ
  | [], p => p []
  | x :: xs, p => marginal xs (fun w => p ((x,false)::w) + p ((x,true)::w))

structure Law (out inp : Bool → ℝ) (p : Mass) : Prop where
  unit : p [] = 1
  nonneg : ∀ w, 0 ≤ p w
  forget : ∀ w, p (w ++ [(false,false)]) + p (w ++ [(false,true)]) +
    (p (w ++ [(true,false)]) + p (w ++ [(true,true)])) = p w
  fresh : ∀ w z, p ((false,z)::w) + p ((true,z)::w) = inp z * p w
  iid : ∀ bits, marginal bits p = product out bits

def Three (f : Toss → Bool) (w : Word) : Prop :=
  ∃ (u : Word) (a b c : Toss) (v : Word), w = u ++ a::b::c::v ∧
    f a = true ∧ f b = true ∧ f c = true

def Bound (p : Mass) (f : Toss → Bool) (k : ℕ) :=
  ∀ w, w.length = k → 0 < p w → Three f w

def agree (e : Toss) := e.1 == e.2
def hit (e : Toss) := e.1 != e.2
def relaxed (e : Toss) := e.1 || e.2

/-- For d=true the output has bias 3/4, the input 1/4.
For d=false the output has bias 1/4, the input 3/4. -/
def Possible (d : Bool) (k : ℕ) :=
  ∃ p : Mass, Law (bias d) (bias (!d)) p ∧ Bound p agree k

end
end Eighteen
