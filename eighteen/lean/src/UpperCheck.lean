import Clockwork

/-! Integer stationarity, input and output equations, and all
permitted moves of the eighteen-site machine. An edge from s to t
has label (x,z), in the order output, input. -/
namespace Eighteen
namespace Upper

def count (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count f n + f n

def mult (b : Bool) : Nat := if b then 1 else 3

structure Plan where
  start : Nat → Nat
  turn : Nat → Bool → Nat
  state : Nat → Clock
  r : Nat → Nat → Nat
  edge : Nat → Nat → Bool → Bool → Nat → Nat

def through (P : Plan) (h j : Nat) (x : Bool) :=
  if P.turn h x = j then P.start h * mult x else 0

def stable (P : Plan) (j : Nat) : Bool :=
  (count (fun h => through P h j false + through P h j true) 7 == 4 * P.start j)

def sends (P : Plan) (h s : Nat) (z : Bool) : Bool :=
  (count (fun t => P.edge h s false z t + P.edge h s true z t) 40 ==
    mult z * P.r h s)

def receives (P : Plan) (h t : Nat) (x : Bool) : Bool :=
  (count (fun s => P.edge h s x false t + P.edge h s x true t) 40 ==
    mult x * P.r (P.turn h x) t)

def permitted (P : Plan) (h s t : Nat) (x z : Bool) : Bool :=
  let a := advance (P.state s) (x != z)
  let b := P.state t
  (P.edge h s x z t == 0) || ((a.age ≤ b.age) && (b.tail ≤ a.tail))

def neighbours (P : Plan) (h s t : Nat) : Bool :=
  permitted P h s t false false && permitted P h s t false true &&
  permitted P h s t true false && permitted P h s t true true

def testState (P : Plan) (h s : Nat) : Bool :=
  liveTest 16 (P.state s) && (0 < P.r h s) &&
  sends P h s false && sends P h s true &&
  receives P h s false && receives P h s true &&
  checkAll (neighbours P h s) 40

def testRecord (P : Plan) (h : Nat) : Bool :=
  (P.turn h false < 7) && (P.turn h true < 7) && stable P h &&
  (count (P.r h) 40 == 3000000) && checkAll (testState P h) 40

structure Done (P : Plan) : Prop where
  mass : count P.start 7 = 64
  rows : ∀ h < 7, testRecord P h = true

structure Source where
  size : Nat
  failure : Nat
  input : Nat
  output : Nat

def routes (d : Source) (x z : Bool) (t : Nat) : Nat :=
  let a := if x then (if z then 0 else d.output) else (if z then d.input else d.failure)
  a / 16777216^t % 16777216

inductive Lookup (α : Type) where
  | one : α → Lookup α
  | split : Lookup α → Lookup α → Lookup α

def get {α : Type} : Lookup α → Nat → α
  | .one a, _ => a
  | .split a b, n => if n % 2 = 0 then get a (n/2) else get b (n/2)

end Upper
end Eighteen
