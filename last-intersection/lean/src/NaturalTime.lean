import FamilyConclusion
import Mathlib.Data.PNat.Basic
open Set Function
namespace Feedback
variable {n m k l b t i j r s u v p q a d h z : ℕ}
variable {A B R E D U V : Set ℕ+}

def syndetic : Set (Set ℕ+) :=
  {B | ∃ h : ℕ, ∀ n : ℕ, ∃ u ∈ B, n ≤ u.val ∧ u.val < n+h}

theorem natural_conditions : Conditions syndetic where
  ascent := by
    rintro B A ⟨h,g⟩ f
    refine ⟨h,fun n => ?_⟩
    obtain ⟨u,e,p⟩ := g n
    exact ⟨_,f e,p⟩
  positive := by
    rintro B ⟨_,g⟩
    obtain ⟨u,e,_⟩ := g 0
    exact ⟨_,e⟩
  lift := by
    rintro B a ⟨h,g⟩
    refine ⟨h+a.val,fun n => ?_⟩
    obtain ⟨u,e,p,q⟩ := g n
    have r : (a+u).val = a.val + u.val := rfl
    refine ⟨a+u,e,?_,?_⟩ <;> rw [r] <;> omega

theorem idempotent_words :
    crossed (generated syndetic) ⊆ plus (crossed (generated syndetic)) (crossed (generated syndetic)) :=
  abstract_idempotence natural_conditions

/- Binary words are functions on ℕ used only up to their
   indicated length. Intervals always exclude the right end. -/

abbrev Tape := ℕ → Bool

structure Block where
  size : ℕ
  word : Tape
  big : 0 < size

def ok (R : Set ℕ+) (t : ℕ) := t = 0 ∨ ∃ u ∈ R, u.val = t

theorem nonzero {w : ℕ+} (e : ok R w.val) : w ∈ R := by
  rcases e with e|⟨x,g,q⟩
  · exact (w.pos.ne' e).elim
  exact (show x = w from Subtype.ext q) ▸ g

def allowed (R : Set ℕ+) (y : Tape) (a b : ℕ) :=
  ∀ t, a ≤ t → t < b → y t = true → ok R t

def fits (R : Set ℕ+) (P : Block) (a : ℕ) :=
  ∀ i < P.size, P.word i = true → ok R (a+i)

def matchAt (y : Tape) (P : Block) (t : ℕ) :=
  ∀ i < P.size, y (t+i) = P.word i

def estimate (R : Set ℕ+) (d : Block → ℕ) :=
  ∀ P, fits R P 0 → ∀ t, ∃ s, t ≤ s ∧ s < t+d P ∧ fits R P s

theorem single_estimate (p : rich syndetic R) (P : Block) :
    ∃ h : ℕ, fits R P 0 → ∀ t, ∃ s, t ≤ s ∧ s < t+h ∧ fits R P s := by
  let E : Set ℕ+ := {u | u.val < P.size ∧ P.word u.val = true}
  have f : E.Finite :=
    (finite_lt_nat P.size).preimage (show InjOn (fun u : ℕ+ => u.val) _ from
      fun _ _ _ _ v => Subtype.ext v) |>.subset (fun _ v => v.1)
  by_cases y : fits R P 0
  · have g : E ⊆ R := by
      intro u h
      exact nonzero (by simpa only [Nat.zero_add] using y u.val h.1 h.2)
    obtain ⟨h,z⟩ := p E f g
    refine ⟨h,fun _ t => ?_⟩
    obtain ⟨s,⟨a,b⟩,l,u⟩ := z t
    refine ⟨s.val,l,u,fun i d c => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl|e
    · exact Or.inr ⟨s,a,by simp⟩
    let j : ℕ+ := ⟨i,e⟩
    exact Or.inr ⟨j+s,b j ⟨d,c⟩,Nat.add_comm i s.val⟩
  exact ⟨0,fun q => (y q).elim⟩

theorem have_estimate (p : rich syndetic R) : ∃ d, estimate R d := by
  choose d h using single_estimate p
  exact ⟨d,h⟩

end Feedback

#print axioms Feedback.natural_conditions
#print axioms Feedback.idempotent_words
#print axioms Feedback.nonzero
#print axioms Feedback.single_estimate
#print axioms Feedback.have_estimate
