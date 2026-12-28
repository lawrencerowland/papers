import Dial
import Tape
import Worlds

open TheoremIV Bearer Trays Trays.Instruments Trays.Protocol
open scoped Classical
section
variable {q : ℕ} {D W X V A : Type} {here : W}

example [Fintype D] [Nonempty D] (hq : 0 < q)
    {f : D → W → X → V} (h : Pass q f here) (r : Fail f here) (w : W) :
    (q+1).factorial ≤ 2 * (catalogue f w).card ∧
    (catalogue f w).card ≤ Fintype.card D :=  -- TEST roster
  modal_bound hq h r w

example (hq : 2 ≤ q) {f : D → W → X → V}
    (h : Pass q f here) (i : D) (w : W)
    (r : ¬Flag (installation D here) (plus f) (some i) w) :
    ¬HasEssence (installation D here) (pooled q f) (some i) w :=  -- TEST pooled
  pooled_empty hq h i w r

example [Fintype V] (hq : 2 ≤ q) (f : D → W → X → V)
    (P : Property (Option D) W → Prop) (inc : ∀ U, pooled q f U → P U)
    (ref : ∀ U, P U → Admit (plus f) U) (meet : Meetings P) (i : D) (w : W) :
    Scott (installation D here) P (some i) w ↔
    Flag (installation D here) (plus f) (some i) w :=  -- TEST meetings
  closing hq f here P inc ref meet i w

example [Fintype D] [Nonempty D] [Fintype W] (hq : 2 ≤ q)
    {f : D → W → List A → V}
    (pass : Pass q f here) (fail : Fail f here)
    (menu : ExactMenu f Replies) (cost : 2 * Fintype.card D = (q+1).factorial) :
    2 * ((q+1)/2) ≤ Fintype.card W :=  -- TEST worlds
  worlds hq here pass fail menu cost

end

open Trays.FiniteReaders
section
example {V W D : Type} {f : D → W → List Unit → V} (menu : ExactMenu f Replies)
    (here : W) (i : D) (w : W) :
    Scott (installation D here) (Allowed f) (some i) w ↔
    Flag (installation D here) (plus f) (some i) w :=  -- TEST unary
  one_button menu here i w

example {K : Type} [Fintype K] (c : ℤ → K) :
    ∃ a b : ℤ, ∃ n : a ≠ b, ∀ j k p, glass Tape.raw c (Tape.bijection n j k p) k = glass Tape.raw c p j :=  -- TEST tapes
  Tape.matched c

example {a b : ℤ} (n : a ≠ b) (j k : ℤ) (p r : Labels.Stone) (l m : List Bool) :
    Tape.raw (Tape.bijection n j k p) k l = Tape.raw (Tape.bijection n j k r) k m ↔
    Tape.raw p j l = Tape.raw r j m :=  -- TEST cross
  Tape.cross n j k p r l m

example {V X : Type} (f : X → V) (c : (Set.range f).Countable) :
    ∃ R : V → V → Prop, Symmetric R ∧
    ∀ g : X → V, (∀ x y, R (g x) (g y) ↔ R (f x) (f y)) → g = f :=  -- TEST comparison
  Comparison.isolates f c

example (here : ℤ) :
    Six (installation Labels.Stone here) (Allowed Tape.raw) ∧
    ∀ i j, Scott (installation Labels.Stone here) (Allowed Tape.raw) (some i) j ∧
      ¬HasEssence (installation Labels.Stone here) (Allowed Tape.raw) (some i) j := by  -- TEST vacancy
  have h := Tape.found here
  exact ⟨(FiniteReaders.vote h).1, fun _ _ => ⟨all_pass h _ _, no_essences h (Tape.lost here) _ _⟩⟩

end
