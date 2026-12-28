import Closure
open FiniteSums Set Function MeasureTheory
open scoped BigOperators Classical
variable {X I J W : Type} [AddCommMonoid X] [Fintype I] [Fintype J]
variable {P Q : X → Prop} {r k n m : ℕ} {A B : Set ℕ}
variable {f : I → X → ℤ} {G : Tests} {N : Set (Set ℤ)} {u : I → ℤ}
variable {C D : Set ℤ} {δ a : ℝ}
variable [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
variable {T : W → W} {l : W → ℝ}

example (z : often P) (e : ¬often Q) : often (fun x => P x ∧ ¬Q x) := -- TEST discard
  z.remove e

example {U : Vec r → Prop} : often U ↔ large U := -- TEST boxes
  often_box

example [Nonempty I] (q : manySums P) :
    manySums (piles (I:=I) P) := -- TEST array
  q.test

example : manySums (fun n => n ∈ A) ↔ abundant A := -- TEST scalar
  manySums_nat

example {p : X → ℤ} (e : integralPoly X p) : p 0 = 0 := -- TEST origin
  e.zero

example (z : allowance u ≤ k) (i : I) :
    (padded k n u i : ℤ) = k + (n:ℤ) + u i := -- TEST signs
  padded.value z i

example [Nonempty J] (s : MeasurePreserving T μ μ) (w : Word A T l)
    (R : J → Prop) (v : J → I → ℤ) (h : J → ℕ)
    (d : δ < mean (fun j => bit (R j) * score μ T l (v j))) :
    ∃ b : ℕ, δ ≤ mean (fun j => bit (R j ∧ ∀ i, readAt A ((b:ℤ) + h j + v j i))) := -- TEST copy
  signed_copy s w R v h d

example (s : MeasurePreserving T μ μ) (w : Word A T l) (p : often P)
    (d : 0 < a) (h : ∀ x, P x → a ≤ score μ T l (fun i => f i x)) :
    often (extendBy P A f) := -- TEST extend
  append_time s w p d h

example [Nonempty I] (z : PolyInput N A f)
    (h : ∀ D ∈ N, often (fun x => P x ∧ allIn D f x)) :
    often (extendBy P A f) := -- TEST estimate
  z.step h

example (t : often (extendBy (blockSums P A f k) A (togetherAt f k))) :
    often (blockSums P A f (k+1)) := -- TEST next
  block_next t

example (b : family f) (v : aligns f k D C m)
    (z : often (blockSums (piles (I:=Fin m) P) (A ∩ traceNat C) (allFolds f (Fin m)) k)) :
    often (fun x => blockSums P A f k x ∧ allIn D (togetherAt f k) x) := -- TEST pick
  choose_rows b v z

example (d : PolynomialData G N) (x : grid X) (p : manySums P)
    (h : everywhere G A) (b : family f) :
    often (blockSums P A f k) := -- TEST target
  all_blocks d k x p h b

example (d : PolynomialData G N) (t : allTests G ⊆ IPtests) (x : grid X)
    (p : manySums P) (h : abundant A) (b : family f) :
    manySums (extendBy P A f) := -- TEST closure
  FiniteSums.closure d t x p h b

example (d : PolynomialData G N) (t : allTests G ⊆ IPtests)
    {g : I → ℕ → ℤ} (p : abundant B) (h : abundant A) (b : family g) :
    manySums (fun v : ℕ × ℕ => v.1 ∈ B ∧ ∀ i, readAt A ((v.2:ℤ) + g i v.1)) := -- TEST twoSets
  scalar_closure d t p h b

