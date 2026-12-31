import MatrixWords
/-! Every finite yes-no table is represented in the two centrality tests on one uniformly recurrent automatic record. The two-by-two diagonal separates them with six states. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {I J : Type} [Finite I] [Nonempty J] {M : I → J → Bool}
variable {D : Reader (Option I × Digit)} {w : Word}

def truthInput (M : I → J → Bool) (j : J) : Option I → Digit
  | none => 0
  | some i => if M i j then 1 else 0

def truthAnswer (x : Option I × Digit) : Bool := decide (x.2 = 1)
def truthWord (D : Reader (Option I × Digit)) := readerWord D (none,0) truthAnswer

theorem column_yes (M : I → J → Bool) (j : J) :
    (∃ i, truthAnswer (i,truthInput M j i) = true) ↔ ∃ i, M i j = true := by
  constructor
  · rintro ⟨_|i,e⟩
    · simp [truthAnswer,truthInput] at e
    refine ⟨i,?_⟩
    by_contra h
    simp [truthAnswer,truthInput,h] at e
  rintro ⟨i,h⟩
  exact ⟨some i,by simp [truthAnswer,truthInput,h]⟩

theorem row_yes (M : I → J → Bool) :
    (∃ i, ∀ j, truthAnswer (i,truthInput M j i) = true) ↔ ∃ i, ∀ j, M i j = true := by
  constructor
  · rintro ⟨_|i,e⟩
    · have x := e (Classical.arbitrary J)
      simp [truthAnswer,truthInput] at x
    refine ⟨i,fun j => ?_⟩
    by_contra h
    have x := e j
    simp [truthAnswer,truthInput,h] at x
  rintro ⟨i,h⟩
  exact ⟨some i,fun j => by simp [truthAnswer,truthInput,h]⟩

theorem quantifier_order (M : I → J → Bool) :
    ∃ (b : ℕ) (l : 1 < b) (A : ℕ → Option I × Digit → Option I × Digit),
      A 0 = id ∧ let w := truthWord (normalReader l A)
      Uniform w ∧ w 0 = false ∧
      (Inside.Strong (positiveDates (days w)) ↔ ∀ j, ∃ i, M i j = true) ∧
      (Inside.RightSide.hyper (positiveDates (days w)) ↔ ∃ i, ∀ j, M i j = true) ∧
      (days w ∈ central ↔ ∃ i, ∀ j, M i j = true) := by
  letI := Fintype.ofFinite I
  obtain ⟨b,l,A,d,h⟩ := make_matrix (truthInput M) none
  have z : ∀ j, truthInput M j none = 0 := fun _ => rfl
  have t := (matrix_right h z truthAnswer).trans (row_yes M)
  refine ⟨b,l,A,d,matrix_uniform h _ _,?_,
    (matrix_strong h z truthAnswer).trans (forall_congr' (column_yes M)),t,
    (automatic_answer (identity_first h.1 _) _).symm.trans t⟩
  simp only [truthWord,readerWord,comp_apply,pass,Reader.nil,id_eq]
  simp [truthAnswer]

theorem six_state_gap :
    ∃ (b : ℕ) (l : 1 < b) (A : ℕ → Option Bool × Digit → Option Bool × Digit),
      A 0 = id ∧ let w := truthWord (normalReader l A)
      Uniform w ∧ w 0 = false ∧ Inside.Strong (positiveDates (days w)) ∧
      ¬Inside.RightSide.hyper (positiveDates (days w)) ∧ days w ∉ central := by
  obtain ⟨b,l,A,d,r,z,t,e,h⟩ := quantifier_order (fun i j : Bool => decide (i=j))
  have q : ¬∃ i, ∀ j : Bool, decide (i=j) = true := by decide
  exact ⟨b,l,A,d,r,z,t.mpr (fun i => ⟨i,decide_eq_true rfl⟩),mt e.mp q,mt h.mp q⟩
end
end Lens

#print axioms Lens.column_yes
#print axioms Lens.row_yes
#print axioms Lens.quantifier_order
#print axioms Lens.six_state_gap
