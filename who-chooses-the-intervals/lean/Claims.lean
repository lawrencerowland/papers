import FirstTerm
open BinaryDays Function Set
open scoped BigOperators

example : ¬∀ A : Set ℕ, strongly IPzero A → strongly IP A := -- TEST question
  question_6_3

example : strongly IPzero red := -- TEST finite
  strong_zero

example : ¬strongly IP red := -- TEST strong
  failure

example : ¬IP red := -- TEST infinite
  not_IP

example {G : ℕ → Set ℕ} (g : ∀ i, thick (G i)) (r : ℕ) :
    ∃ x : ℕ → ℕ, StrictMono x ∧ Injective (fun F : Finset ℕ => ∑ i ∈ F, x i) ∧
      schedule red G r x := -- TEST moving
  moving g r

example {G : ℕ → Set ℕ} {m : ℕ} (g : ∀ i, thick (G i)) (o : m%2 = 1) :
    let d := 2^m-1
    d ∈ red ∧ ∃ x : ℕ → ℕ,
      (∀ i, d + ∑ j ∈ Finset.range i, x j < x i) ∧
      (∀ F : Finset ℕ, ∀ h : F.Nonempty, ∀ a, F.card + a ≤ 2^m →
        a*d + ∑ i ∈ F, x i ∈ red ∩ G (F.max' h)) := -- TEST fixed
  fixed_first g o

example {m : ℕ} (o : m%2 = 1) :
    (∃ x : ℕ → ℕ, x 0 = 2^m-1 ∧ ∀ F : Finset ℕ, F.Nonempty →
      F ⊆ Finset.range (2^m) → ∑ i ∈ F, x i ∈ red) ∧
    (∀ x : ℕ → ℕ, x 0 < 2^m → ∃ F : Finset ℕ, F.Nonempty ∧
      F ⊆ Finset.range (2^m+1) ∧ ∑ i ∈ F, x i ∉ red) := -- TEST sharp
  sharp o

example {H : Set ℕ} (t : thick H) (b : ℕ) : ∃ p, pad H b p := -- TEST pad
  padding t b

example (x : ℕ → ℕ) {m : ℕ} (h : x 0 < 2^m) :
    ∃ F : Finset ℕ, F.Nonempty ∧ (∀ i ∈ F, i ≤ 2^m) ∧ ∑ i ∈ F, x i ∉ red := -- TEST limit
  no_extension x h

example {m k : ℕ} (h : 0 < k) (p : k ≤ 2^m) : weight (k*(2^m-1)) = m := -- TEST complement
  repeated h p

example (s j : ℕ) :
    ∃ u, s < 2^j*u ∧ 2^j*u ≤ s+3*2^j ∧ weight u % 2 = 0 := -- TEST even
  even_choice s j

example {p : ℕ → ℕ} (s : dominates p) :
    Injective (fun F : Finset ℕ => ∑ i ∈ F, p i) := -- TEST separate
  unique_sums s

