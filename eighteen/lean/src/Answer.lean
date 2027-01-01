import Strict

/-! The exact length with a start anywhere in the given interval.
All quantifiers refer to the process in its original colours. -/
namespace Eighteen
open Classical
noncomputable section
namespace Line
open Set Filter MeasureTheory
open MeasurableSpace
open CoinQuestion

theorem at_tip (x : World) (i : ℤ) (n : ℕ) :
    Three agree (page x i n) ↔
      ∃ s : ℤ, i + 1 - n ≤ s ∧ s + 2 ≤ i ∧ threeAt x s := by
  induction n generalizing i with
  | zero =>
    constructor
    · intro h
      have k := three_length h
      rw [page_len] at k
      omega
    · rintro ⟨s,a,b,_⟩;omega
  | succ n ih =>
    by_cases l : n < 2
    · constructor
      · intro h
        have k := three_length h
        rw [page_len] at k
        omega
      · rintro ⟨s,a,b,_⟩;omega
    obtain ⟨u,rfl⟩ : ∃ u, n = u+2 := ⟨n-2,by omega⟩
    have eq : Three agree (page x i (u+2+1)) ↔
        threeAt x (i-2) ∨ Three agree (page x (i-1) (u+2)) := by
      simp only [page,three_cons,threeAt,agree,beq_iff_eq,
        show i-2+1 = i-1 by omega,show i-2+2 = i by omega,show i-1-1 = i-2 by omega]
      simp [and_comm,and_left_comm,and_assoc]
    rw [eq,ih]
    constructor
    · rintro (p|⟨s,a,b,k⟩)
      · exact ⟨i-2,by omega,by omega,p⟩
      · exact ⟨s,by omega,by omega,k⟩
    · rintro ⟨s,a,b,k⟩
      by_cases e : s = i-2
      · exact Or.inl (e ▸ k)
      · exact Or.inr ⟨s,by omega,by omega,k⟩

theorem inside (x : World) (k : ℕ) :
    (∀ t : ℤ, ∃ s : ℤ, t ≤ s ∧ s+2 < t+k ∧ threeAt x s) ↔
      ∀ i : ℤ, Three agree (page x i k) := by
  simp only [at_tip]
  constructor
  · intro f i
    obtain ⟨s,a,b,g⟩ := f (i+1-k)
    exact ⟨s,a,by omega,g⟩
  · intro f t
    obtain ⟨s,a,b,g⟩ := f (t+k-1)
    exact ⟨s,by omega,by omega,g⟩

theorem reads_as (d : Bool) (k : ℕ) : request d k ↔ Process d k := by
  simp only [request, Process, Stationary, shift, Fresh, Output, inputEvent,
    strict, iid_iff, chance_eq, inside]
  rfl

theorem answer (d : Bool) (k : ℕ) : request d k ↔ 18 ≤ k :=
  (reads_as d k).trans (exact_process d k)

end Line
end
end Eighteen
