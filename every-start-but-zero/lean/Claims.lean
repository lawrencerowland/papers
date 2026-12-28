import ShiftProblem

open DayZero DayZero.Mark

example : C ≠ sumFamily C C := -- TEST family
  unequal

example : A ∈ sumFamily C C ∧ A ∉ C := -- TEST sum
  answer

example : ∃ Y : Set Time, (∀ n : Time, centralReturns (advance Y n)) ∧ ¬ centralReturns Y := -- TEST extreme
  extreme

example (n : Time) : centralReturns (advance A n) := -- TEST shift
  advanced n

example (n : Time) : ¬ pointwise (advance Aᶜ n) := -- TEST dual
  nowhere n

example : Aᶜ ∈ R ∧ Aᶜ ∉ sumFamily R R := -- TEST dual_sum
  dual_answer

example : ¬containsFS redDays := -- TEST ip
  excludes_FS

example (u : ℕ) (p : u ∈ redDays) :
    ∃ b : ℕ, 0 < b ∧ ∀ t, b ∣ t → t ∈ redDays → t+u ∉ redDays := -- TEST pair
  clash p

example (n t : ℕ) : plainBlock n (cut diary (t * width n)) := -- TEST aligned
  aligned n t

example (n : ℕ) (y : Row) (p : plainBlock (n+1) y) :
    ∃ i < 5, ∀ t < width n, y (i * width n + t) = V n (slot n) t := -- TEST repeat
  present p

example (a : ℕ) (e : 0 < a) : edit a ∈ language := -- TEST edit
  edits_live e

example (a : ℕ) : edit a a = red := -- TEST hit
  hit a

example (a t : ℕ) (h : 0 < a) (p : width a ≤ t) :
    step^[t] (here a h) = step^[a+t] original := -- TEST match
  coincides h p

example : ¬dcS redDays := -- TEST origin
  misses

