import Clockwork

/-! The numerical test for the obstruction at seventeen. Both reward
and potential have had constants added, so the kernel only has to
check natural-number calculations. No floating point arithmetic. -/
namespace Eighteen
namespace Lower

structure Row where
  zero : Nat
  one : Nat
  low : Nat
  high : Nat
  packed : Nat

def offset : Nat := 3000000

def value (u : Row) (s : Clock) : Nat :=
  (u.packed / (16777216 ^ (slot s))) % 16777216

def hitOne (r v : Row) (s : Clock) := r.high + value v (advance s true)
def whenZero (r u v : Row) (s : Clock) : Nat :=
  let i := hitOne r v s
  if liveTest 15 (advance s false) then max i (r.low + value u (advance s false)) else i
def whenOne (r u v : Row) (s : Clock) : Nat :=
  max (hitOne r v s) (r.low + value u (advance s true))

def checkState (r u v : Row) (s : Clock) : Bool :=
  if liveTest 15 s then
    decide (3*whenZero r u v s + whenOne r u v s + 64 ≤ 4*(value r s + offset))
  else true

def valid (r u v : Row) : Bool :=
  (3*r.low + r.high == 4*offset) &&
  checkAll (fun i => checkState r u v (readSlot i)) 45

def meets (T : Nat → Row) (N h : Nat) : Bool :=
  let r := T h
  (r.zero < N && r.one < N) && valid r (T r.zero) (T r.one)

def Table (T : Nat → Row) (N : Nat) := ∀ h < N, meets T N h = true

inductive Tree where
  | leaf : Row → Tree
  | branch : Tree → Tree → Tree

def lookup : Tree → Nat → Row
  | .leaf r, _ => r
  | .branch a b, n => if n % 2 = 0 then lookup a (n/2) else lookup b (n/2)

end Lower
end Eighteen
