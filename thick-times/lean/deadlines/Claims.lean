import StrongPartition

open ThickTimes ThickTimes.Regular

example : CompactDescription target ∧ timed target := -- TEST target
  ⟨compact_description, timing compact_description⟩

example (A : Set ℕ) : sigmaAllowed A ↔ CompactDescription A := -- TEST sigma
  sigma_iff

example (A : Set ℕ) : CompactDescription A ↔ timed A := -- TEST timed
  criterion

example (A : Set ℕ) (h : timed A) : DynamicallyThick A := -- TEST hit
  timed_thick h

example (A S : Set ℕ) (h k : ℕ) (p : Syndetic S) :
    Syndetic (S ∩ repair A S h k) := -- TEST repair
  restored A h k p

example (A : Set ℕ) (X : Word) :
    support (lastChoice A X) = A ∪ (support X)ᶜ := -- TEST choice
  choice_eq A X

example (A : Set ℕ) (h : timed A) : ∃ G : ℕ → Set ℕ, (⋃ n, G n) = A ∧
    Pairwise (fun n m => Disjoint (G n) (G m)) ∧
    (∀ n, DynamicallyThick (G n) ∧ CompactDescription (G n)) := -- TEST split
  ThickTimes.Regular.split h

example (A J : Set ℕ) (d : ℕ → ℕ) (a : found A d) (p : ∀ k, ∃ i ≥ k, i ∈ J) :
    timed (A ∩ band d J) := -- TEST thinning
  thinning a p

