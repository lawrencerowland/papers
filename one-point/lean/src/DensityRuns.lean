import Mathlib.Data.Set.Countable
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.PushNeg

/-! Piecewise syndetic sets on the natural numbers. No topology is assumed. -/
namespace Joint
open Set Classical
noncomputable section

abbrev Dates := Set ℕ
abbrev Bits := ℕ → Bool

/-- A run tests its first and last positions too. -/
def Run (A : Dates) (h a L : ℕ) :=
  ∀ j, a ≤ j → j ≤ a+L → ∃ t ∈ A, j ≤ t ∧ t ≤ j+h

def Frequent (A : Dates) (h : ℕ) :=
  ∀ m L, ∃ a ≥ m, Run A h a L

def PS (A : Dates) := ∃ h, Frequent A h

def Thin (A : Dates) := ∃ N, ∀ n ∈ A, n < N

variable {A B C : Dates} {h : ℕ}

theorem Frequent.up (v : Frequent A h) (p : A ⊆ B) : Frequent B h := by
  intro m L
  obtain ⟨a,g,r⟩ := v m L
  refine ⟨a,g,fun j l e => ?_⟩
  obtain ⟨t,a',w⟩ := r j l e
  exact ⟨t,p a',w⟩

theorem PS.up (v : PS A) (p : A ⊆ B) : PS B :=
  ⟨_,v.choose_spec.up p⟩

theorem PS.late (v : PS A) (k : ℕ) : ∃ t ∈ A, k ≤ t := by
  obtain ⟨h,p⟩ := v
  obtain ⟨a,l,w⟩ := p k 0
  obtain ⟨t,g,q,_⟩ := w a le_rfl (by omega)
  exact ⟨t,g,l.trans q⟩

theorem PS.notThin (p : PS A) (v : Thin A) : False := by
  obtain ⟨N,w⟩ := v
  obtain ⟨t,a,e⟩ := p.late N
  exact (w t a).not_le e

theorem Thin.sub (p : Thin B) (e : A ⊆ B) : Thin A :=
  ⟨_,fun n z => p.choose_spec n (e z)⟩

theorem Thin.join (p : Thin A) (q : Thin B) : Thin (A ∪ B) := by
  obtain ⟨N,v⟩ := p
  obtain ⟨M,u⟩ := q
  refine ⟨N+M,fun n e => ?_⟩
  rcases e with a|b
  · have := v n a
    omega
  · have := u n b
    omega

theorem PS.either (v : PS (A ∪ B)) : PS A ∨ PS B := by
  by_cases s : PS A
  · exact Or.inl s
  obtain ⟨h,e⟩ := v
  right
  refine ⟨h,fun m L => ?_⟩
  have a : ¬Frequent A (L+h) := fun d => s ⟨_,d⟩
  unfold Frequent Run at a
  push_neg at a
  obtain ⟨N,K,p⟩ := a
  obtain ⟨b,w,d⟩ := e (m+N) (K+L)
  obtain ⟨j,l,r,u⟩ := p b (by omega)
  refine ⟨j,by omega,fun t q z => ?_⟩
  obtain ⟨n,g,c,x⟩ := d t (by omega) (by omega)
  refine ⟨n,?_,c,x⟩
  rcases g with g|g
  · have := u n g (by omega)
    omega
  · exact g

theorem PS.without (v : PS A) (p : Thin (A ∩ B)) : PS (A \ B) := by
  have e : A ⊆ (A ∩ B) ∪ (A \ B) :=
    fun i a => if h : i ∈ B then Or.inl ⟨a,h⟩ else Or.inr ⟨a,h⟩
  exact (v.up e).either.resolve_left (fun t => t.notThin p)

theorem PS.finite_union {α : Type} {E : α → Dates} {F : Set α}
    (f : F.Finite) (h : PS (⋃ i ∈ F, E i)) : ∃ i ∈ F, PS (E i) := by
  revert h
  refine Set.Finite.induction_on f (fun h => ?_) @fun i S _ _ ih h => ?_
  ·
    have : PS ∅ := by simpa using h
    exact (this.notThin ⟨0,fun _ p => p.elim⟩).elim
  · rw [biUnion_insert] at h
    rcases h.either with a|a
    · exact ⟨i,mem_insert _ _,a⟩
    · obtain ⟨j,t,v⟩ := ih a
      exact ⟨j,mem_insert_of_mem _ t,v⟩

end
end Joint

#print axioms Joint.Frequent.up
#print axioms Joint.PS.up
#print axioms Joint.PS.late
#print axioms Joint.PS.notThin
#print axioms Joint.Thin.sub
#print axioms Joint.Thin.join
#print axioms Joint.PS.either
#print axioms Joint.PS.without
#print axioms Joint.PS.finite_union
