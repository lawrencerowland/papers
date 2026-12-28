import Ranks
import Mass
import Tally

/- Type checks of selected conclusions. The replay script also alters the
   lines marked TEST, requesting the same proof of a different statement.
   Rejection checks sensitivity to the text. It is not a proof of falsity. -/
open Trays Trays.Rigidity Trays.Partial Trays.Tally Finset
open scoped Classical BigOperators
section
attribute [local instance 2000] Trays.Partial.tableEq
variable {X V : Type*} {q : ℕ} {A B S : Finset (X → V)} {w z : X → V}

example (hq : 0 < q) (matchB : Covers q A B) (mem : w ∈ A) (no : w ∉ B) :
    q * (q+1) ≤ 2 * B.card :=  -- TEST one
  one hq matchB mem no

example (hq : 3 ≤ q) (same : Pair q A B) (a : w ∈ A \ B) (b : z ∈ B \ A) :
    q * q ≤ A.card :=  -- TEST square
  square hq same a b

example (hq : 3 ≤ q) :
    ∃ A B : Finset (Option (Fin (q+1)) → Fin (q+1)), Pair q A B ∧
      (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ A.card = q*q ∧ B.card = q*q :=  -- TEST construction
  square_sharp hq

example (hq : 0 < q) (s : S.Nonempty) (hidden : ¬Alone q S) :
    (q+1).factorial ≤ S.card :=  -- TEST isolation
  factorial_bound hq s hidden

example {I : Type*} (T : I → Finset (X → V)) (hq : 0 < q)
    (i : I) (hn : (T i).Nonempty) (same : ∀ j k, Covers q (T j) (T k))
    (missing : ∀ w ∈ T i, ∃ j, w ∉ T j) :
    (q+1).factorial ≤ 2 * (T i).card :=  -- TEST trays
  worlds_bound T hq i hn same missing

example (hq : 2 ≤ q) (s : S.Nonempty) (sub : A ⊆ S) (hidden : ¬Alone q S)
    (cover : Covers q S A) (size : 2 * A.card = (q+1).factorial) :
    S.card = (q+1).factorial :=  -- TEST union
  (one_tray hq s sub hidden cover size).1

example (t : Tight q S) (hq : 2 ≤ q) :
    ∃ D : Finset V, D.card = q+1 ∧ Uniform S D ∧ Blocks S := by  -- TEST alphabet
  obtain ⟨D,p⟩ := shaped t hq
  exact ⟨D,p.n,p.u,p.blocks⟩

example {R : Type*} [LinearOrderedAddCommGroup R] {m : (X → V) → R}
    (hq : 0 < q) (v : Vanishes q S m) (h : (live S m).Nonempty) :
    (q+1).factorial ≤ 2 * (positive S m).card ∧
    (q+1).factorial ≤ 2 * (negative S m).card :=  -- TEST signs
  signed hq v h

example {R : Type*} [LinearOrderedAddCommGroup R] {m : (X → V) → R}
    (v : Vanishes q S m) {D : Finset V} (p : Shape q (live S m) D)
    (hw : w ∈ live S m) {a b : V} (ha : a ∈ D) (hb : b ∈ D) (d : a ≠ b) :
    m (twist (live S m) a b w) = -m w :=  -- TEST flip
  flips v p hw ha hb d

example {R : Type*} [LinearOrderedAddCommGroup R] {f g : (X → V) → R}
    (hq : 0 < q) (ng : ∀ w ∈ S, 0 ≤ g w)
    (size : 2 * (S.filter (fun w => 0 < f w)).card < (q+1).factorial)  -- TEST strict
    (h : ∀ c : V → Fin q, ∀ u : X → Fin q,
      ∑ z ∈ S.filter (fun z => c ∘ z = u), f z =
      ∑ z ∈ S.filter (fun z => c ∘ z = u), g z) :
    ∀ w ∈ S, f w = g w :=
  recovery hq ng size h

end

section
variable {I : Type*} [Fintype I] {A B : Finset (I → ℤ)} {q : ℕ} {w z : I → ℤ}

example (pos : 0 < q) (p : Bins.Both (q+1) A B) (a : w ∈ A \ B) (b : z ∈ B \ A) :
    q * (q+1) + 1 ≤ A.card :=  -- TEST bags
  Bins.two_sides pos p a b

example (pos : 0 < q) (s : A.Nonempty) (h : Bins.Hidden q A) (c : Bins.Includes q A B) :
    (q+1).factorial ≤ 2 * B.card :=  -- TEST totals
  Bins.half pos s h c

example {R : Type*} [AddCommGroup R] {m : (I → ℤ) → R}
    (pos : 0 < q) (v : Bins.Mass.Vanishes q A m) (h : (Bins.Mass.live A m).Nonempty) :
    (q+1).factorial ≤ (Bins.Mass.live A m).card :=  -- TEST terms
  Bins.Mass.terms pos v h

example {R : Type*} [LinearOrderedAddCommGroup R] {f g : (I → ℤ) → R}
    (pos : 0 < q) (n : ∀ w ∈ A, 0 ≤ g w)
    (size : 2 * (A.filter fun w => 0 < f w).card < (q+1).factorial)  -- TEST binstrict
    (h : ∀ c : I → Fin q, ∀ u : Fin q → ℤ,
      ∑ z ∈ A.filter (fun z => Bins.totals c z = u), f z =
      ∑ z ∈ A.filter (fun z => Bins.totals c z = u), g z) :
    ∀ w ∈ A, f w = g w :=
  Bins.Mass.recovery pos n size h

end
