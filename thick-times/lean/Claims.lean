import Statement

open ThickTimes ThickTimes.Positive Set

example : ∃ A : Set Time, dT A ∧ ¬form A := -- TEST answer
  answer

example : dT actual := -- TEST actual
  actual_thick

variable {F : Set (Set ℕ)} {A : Set ℕ}

example (e : F.Countable) (p : permitted target F) :
    ∃ x ∈ one, ∀ B ∈ F, ¬Syndetic (visits step x one ∩ B) := -- TEST counter
  shared_counter e p

example (e : F.Countable) (h : Robust F) :
    ∃ B ∈ F, Syndetic (B \ target) := -- TEST outside
  outside e h

example (n : ℕ) : DynamicallyThick (portion n) := -- TEST portion
  parts.1 n

example (e : F.Countable) (p : permitted target F) :
    Dense {x : Point | ∀ B ∈ F, ¬ Syndetic (support x.val ∩ B)} := -- TEST dense
  many_points e p

example (a : A ⊆ target) (e : F.Countable) : ¬Represents A F := -- TEST hereditary
  hereditary a e

example : CompactDescription target := -- TEST compact
  compact_description

example : len 1 = 14 := -- TEST first
  (show len 1 = 14 from rfl)

example : lag 14 = 406 := -- TEST delay
  (show lag 14 = 406 from rfl)

