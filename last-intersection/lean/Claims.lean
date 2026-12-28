import LongIntervals

open Feedback

example : dcPS ⊆ plus dcPS dcPS := -- TEST idempotence
  idempotent

example {A : Set ℕ+} (p : A ∈ dcPS) :
    {n : ℕ+ | {t : ℕ+ | n+t ∈ A} ∈ dcPS} ∈ dcPS := -- TEST shifts
  shifts p

example : plus (preserves dcS) (preserves dcS) ⊆ preserves dcS := -- TEST preserve
  preserves_double

example : dcS = generated syndetic := -- TEST characterize
  characterize

example : dcT = dual dcS := -- TEST dual
  recurrence_dual

example : dcPS = crossed dcS := -- TEST cross
  identify

example (R : Set ℕ+) (h : rich syndetic R) : R ∈ dcS := -- TEST realisation
  realisation h

example (y : Tape) : Minimal (@step y) := -- TEST dynamics
  every_orbit

example (R : Set ℕ+) (d : Block → ℕ) (p : estimate R d) :
    reading p ∈ language (reading p) := -- TEST frequent
  recurs p

example (R : Set ℕ+) (d : Block → ℕ) (p : estimate R d) :
    reading p 0 = true := -- TEST origin
  reading_zero p

example (R : Set ℕ+) (d : Block → ℕ) (p : estimate R d)
    (i : ℕ+) (h : reading p i.val = true) : i ∈ R := -- TEST allowed
  reading_allowed p i h

example (R : Set ℕ+) (d : Block → ℕ) (p : estimate R d) (n : ℕ) :
    n < (book p n).last.size := -- TEST growth
  long p n

example (R : Set ℕ+) (d : Block → ℕ) (F : Finset Block) (p : chain d F) (l r : ℕ) :
    ∃ x, allowed R x l r ∧ covers d R F x l r := -- TEST fill
  fill p R l r

example {G : Type} [AddSemigroup G] {L : Set (Set G)} (p : Conditions L) :
    crossed (generated L) ⊆ plus (crossed (generated L)) (crossed (generated L)) := -- TEST general
  abstract_idempotence p

example (A : Set ℕ+) (h : A ∈ dcPS) : piecewise A := -- TEST stretches
  stretches h

example (A : Set ℕ+) (h : A ∈ dcPS) :
    ∃ R, rich syndetic R ∧ R ∩ Aᶜ ∉ dcS := -- TEST witness
  witness h

