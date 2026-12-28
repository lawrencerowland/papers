import Apart
import NoInfinite
open Function Set
open scoped BigOperators
namespace BinaryDays
variable {a b c d i j k l m n r t u v : ℕ} {A H : Set ℕ}
variable {G : ℕ → Set ℕ} {p : ℕ → ℕ} {F : Finset ℕ}

/- At each stage a new thick target may be specified. There is no
   need for two different targets to have any point in common. -/
def schedule (A : Set ℕ) (G : ℕ → Set ℕ) (r : ℕ) (x : ℕ → ℕ) :=
  ∀ F : Finset ℕ, ∀ e : F.Nonempty, F.card ≤ r →
    (∑ i ∈ F, x i) ∈ A ∩ G (F.max' e)

theorem total (F : Finset ℕ) (d : ℕ) (p : ℕ → ℕ) :
    (∑ i ∈ F, (d+p i)) = F.card*d + ∑ i ∈ F, p i := by
  simp [Finset.sum_add_distrib]

theorem build.places (s : build G (r*d) p)
    (w : ∀ n, 0 < n → n ≤ r → n*d ∈ red) :
    schedule red G r (fun i => d+p i) := by
  intro F e h
  rw [total]
  have v := Nat.mul_le_mul_right d h
  refine ⟨?_,(s.step v e).1⟩
  change weight _ % 2 = 1
  rw [s.parity v]
  exact w _ (Finset.card_pos.mpr e) h

theorem moving (g : ∀ i, thick (G i)) (r : ℕ) :
    ∃ x : ℕ → ℕ, StrictMono x ∧ Injective (fun F : Finset ℕ => ∑ i ∈ F, x i) ∧
      schedule red G r x := by
  let m := 2*r+1
  let d := 2^m - 1
  obtain ⟨p,h⟩ := choose_all g ((r+1)*d)
  have k : d ≤ (r+1)*d := by rw [Nat.add_mul,one_mul]; exact Nat.le_add_left _ _
  refine ⟨fun i => d+p i,fun _ _ a => Nat.add_lt_add_left (h.increasing a) d,
    unique_sums (h.dominates k),?_⟩
  have a : ∀ n, 0 < n → n ≤ r+1 → n*d ∈ red := by
    intro n t q
    have u : r+1 ≤ m := by dsimp only [m];omega
    change weight (n*(2^m-1))%2 = 1
    rw [repeated t (q.trans (u.trans (grow m).le))]
    dsimp only [m]
    omega
  exact fun F e v => h.places a F e (v.trans (Nat.le_succ _))

def IPzero (A : Set ℕ) :=
  ∀ r : ℕ, ∃ x : ℕ → ℕ, ∀ F : Finset ℕ, F.Nonempty → F ⊆ Finset.range r →
    ∑ i ∈ F, x i ∈ A

def strongly (P : Set ℕ → Prop) (A : Set ℕ) :=
  ∀ H, thick H → P (A ∩ H)

theorem strong_zero : strongly IPzero red := by
  intro H t r
  obtain ⟨x,_,_,u⟩ := moving (G:=fun _ => H) (fun _ => t) r
  exact ⟨x,fun F e h => u F e (by simpa using Finset.card_le_card h)⟩

theorem whole : thick univ := fun _ => ⟨0,fun _ _ => mem_univ _⟩

theorem failure : ¬strongly IP red := by
  intro h
  exact not_IP (by simpa only [inter_univ] using h _ whole)

/- Blahodatna--Detmold--Glasscock--Le, Question 6.3. -/
theorem question_6_3 : ¬∀ A : Set ℕ, strongly IPzero A → strongly IP A :=
  fun p => failure (p _ strong_zero)

end BinaryDays

#print axioms BinaryDays.total
#print axioms BinaryDays.build.places
#print axioms BinaryDays.moving
#print axioms BinaryDays.strong_zero
#print axioms BinaryDays.whole
#print axioms BinaryDays.failure
#print axioms BinaryDays.question_6_3
