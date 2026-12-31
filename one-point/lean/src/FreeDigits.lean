import SearchStop
/-! Any nonempty finite family of maps is the set of nonzero digit actions of a reader whose zero digit is the identity. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {Q : Type} {b n m i j t d k r : ℕ} {x y : Q} {w : Word}
variable {A : ℕ → Q → Q} {o : Q → Bool}
variable {D : Reader Q}
variable {S : Set (Q → Q)} {f g : Q → Q}

def fullAlphabet (D : Reader Q) (S : Set (Q → Q)) :=
  zeroDigit D = id ∧ (∀ i, 0 < i → i < D.base → D.scan 1 i ∈ S) ∧
    ∀ f ∈ S, ∃ i, 0 < i ∧ i < D.base ∧ D.scan 1 i = f

theorem letter_read (l : 1 < b) (A : ℕ → Q → Q) (v : i < b) :
    (normalReader l A).scan 1 i = A i := by
  change A (i%b) ∘ id = A i
  rw [Nat.mod_eq_of_lt v,comp_id]

theorem realise_maps [Finite Q] (u : S.Nonempty) :
    ∃ (b : ℕ) (l : 1 < b) (A : ℕ → Q → Q), A 0 = id ∧ fullAlphabet (normalReader l A) S := by
  letI := Fintype.ofFinite S
  letI : Nonempty S := nonempty_coe_sort.mpr u
  let n := Fintype.card S
  let a := (Fintype.equivFin S).symm
  let A : ℕ → Q → Q := fun i =>
    if h : 0 < i ∧ i < n+1 then (a ⟨i-1,by omega⟩).val else id
  have h : n > 0 := Fintype.card_pos
  have y : 1 < n+1 := by omega
  have z : A 0 = id := by simp [A]
  refine ⟨n+1,y,A,z,(letter_read y A (by omega : 0 < n+1)).trans z,
    fun i g (k : i < n+1) => ?_,fun f l => ?_⟩
  · rw [letter_read y A k]
    dsimp only [A]
    rw [dif_pos ⟨g,k⟩]
    exact Subtype.property _
  obtain ⟨i,e⟩ := a.surjective ⟨f,l⟩
  have b : i.val < n := i.isLt
  have t : i.val+1 < n+1 := by omega
  refine ⟨i.val+1,Nat.succ_pos _,t,?_⟩
  rw [letter_read y A t]
  dsimp only [A]
  rw [dif_pos ⟨Nat.succ_pos _,t⟩]
  exact congrArg Subtype.val ((congrArg a (Fin.ext rfl)).trans e)

theorem identity_zero (h : zeroDigit D = id) (n : ℕ) : D.scan n 0 = id := by
  induction n with
  | zero => exact D.nil _
  | succ n ih =>
    rw [scan_zero,ih,show D.scan 1 0 = id from h]
    rfl

theorem identity_first (h : zeroDigit D = id) (x : Q) : firstState D x :=
  fun n => congrFun (identity_zero h n) _

theorem identity_settled (h : zeroDigit D = id) : settled D :=
  fun n _ => (identity_zero h n).trans (identity_zero h 1).symm
end
end Lens

#print axioms Lens.letter_read
#print axioms Lens.realise_maps
#print axioms Lens.identity_zero
#print axioms Lens.identity_first
#print axioms Lens.identity_settled
