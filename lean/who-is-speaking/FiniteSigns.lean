import Signatures

namespace Cell
open Preimage

theorem partOf {X : Type} {x : X} (a b : List X) :
    x ∈ a ++ b ↔ x ∈ a ∨ x ∈ b := by
  induction a with
  | nil =>
    constructor
    · exact Or.inr
    · rintro (h|h)
      · cases h
      · exact h
  | cons u v ih => rw [List.cons_append, List.mem_cons, List.mem_cons, ih, or_assoc]

def words : (m : Nat) → List (Fin m → Prop)
  | 0 => [fun _ => False]
  | n+1 => (words n).map (fun w => Fin.cases (motive:=fun _ => Prop) False w) ++
    (words n).map (fun w => Fin.cases (motive:=fun _ => Prop) True w)
def alphabet (m : Nat) :=
  (words m).map (fun w => Sign.mk w False) ++ (words m).map (fun w => Sign.mk w True)

theorem wordsLength (m : Nat) : (words m).length = 2^m := by
  induction m with
  | zero => rfl
  | succ n ih => rw [words, List.length_append, List.length_map, List.length_map, ih,
      Nat.pow_succ, Nat.mul_two]

theorem alphabetLength (m : Nat) : (alphabet m).length = 2^(m+1) := by
  rw [alphabet, List.length_append, List.length_map, List.length_map, wordsLength,
    Nat.pow_succ, Nat.mul_two]

theorem propPair (em : EM) (p : Prop) : False = p ∨ True = p := by
  rcases em p with h | h
  · exact .inr (propext ⟨fun _ => h,fun _ => True.intro⟩)
  · exact .inl (propext ⟨False.elim,h⟩)

theorem allWords (em : EM) (m : Nat) (w : Fin m → Prop) : w ∈ words m := by
  induction m with
  | zero =>
    have e : w = fun _ => False := funext (fun i => i.elim0)
    exact e.symm ▸ List.Mem.head _
  | succ n ih =>
    have add : ∀ b : Prop, b = w 0 →
        Fin.cases (motive:=fun _ : Fin (n+1) => Prop) b (fun i => w i.succ) = w := by
      intro b h
      funext i
      cases i using Fin.cases with
      | zero => exact h
      | succ j => exact Fin.cases_succ _
    rw [words,partOf]
    rcases propPair em (w 0) with h | h
    · exact .inl (List.mem_map.mpr ⟨_,ih _,add False h⟩)
    · exact .inr (List.mem_map.mpr ⟨_,ih _,add True h⟩)

theorem allSigns (em : EM) {m : Nat} (s : Sign m) : s ∈ alphabet m := by
  rcases s with ⟨w,b⟩
  rw [alphabet,partOf]
  rcases propPair em b with h | h
  · exact .inl (List.mem_map.mpr ⟨w,allWords em _ _,congrArg (Sign.mk w) h⟩)
  · exact .inr (List.mem_map.mpr ⟨w,allWords em _ _,congrArg (Sign.mk w) h⟩)

end Cell

#print axioms Cell.partOf
#print axioms Cell.words
#print axioms Cell.alphabet
#print axioms Cell.wordsLength
#print axioms Cell.alphabetLength
#print axioms Cell.propPair
#print axioms Cell.allWords
#print axioms Cell.allSigns
