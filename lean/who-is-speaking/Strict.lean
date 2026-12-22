import Equivalence

/- Check the possible quantifier differences in Question 1. It is
   enough to assume extension only on spaces containing an injected
   copy of Nat and only for strictly decreasing families. The one
   base used below has all its members distinct. -/
namespace Preimage
variable {X : Type}

def HasCopy (X : Type) := ∃ g : Nat → X, ∀ i j, g i = g j → i = j
def ProperSteps (B : ListOf X) := ∀ n, ∃ x, B n x ∧ ¬ B (n+1) x
def Narrow : Prop := ∀ X : Type, HasCopy X → ∀ B : ListOf X,
  Descending B → ProperSteps B → Extends B

def mark (x : X) (n i : Nat) : Option X := if i = n then some x else none

theorem copies (x : X) : HasCopy (Samples X) := by
  refine ⟨mark x,?_⟩
  intro i j h
  have e := congrFun h i
  unfold mark at e
  rw [if_pos rfl] at e
  rcases Nat.decEq i j with ne | eq
  · rw [if_neg ne] at e
    cases e
  · exact eq

theorem strictSamples {A : ListOf X} (yes : InhabitedAtEach A) :
    ProperSteps (first (present A)) := by
  intro n
  obtain ⟨z,v⟩ := finiteFill yes n
  let w : Samples X := fun i => if i = n then none else z i
  refine ⟨w,?_,?_⟩
  · intro i t
    obtain ⟨x,s,u⟩ := v i t
    exact ⟨x,(if_neg (Nat.ne_of_lt t)).trans s,u⟩
  · intro h
    obtain ⟨x,s,_⟩ := h n (Nat.lt_succ_self n)
    change (if n = n then none else z n) = some x at s
    rw [if_pos rfl] at s
    cases s

theorem narrowSuffices (h : Narrow) : Simultaneous := by
  intro X A b
  obtain ⟨x,_⟩ := b 0
  obtain ⟨U,u,g⟩ := h _ (copies x) _ (firstFalls _) (strictSamples b)
  exact manyOfOne A u (fun n => u.up (g (n+1)) (fun _ t => t n (Nat.lt_succ_self _)))

theorem asPrinted (h : Narrow) : PUUomega :=
  simultaneousLifts (narrowSuffices h)

theorem cbNarrow : CBPI ↔ Narrow := by
  constructor
  · intro cb X _ B d p
    apply cb X B d
    intro n
    obtain ⟨x,a,_⟩ := p n
    exact ⟨x,a⟩
  · intro h
    apply theorem4ii (asPrinted h)
    apply h Nat ⟨id,fun _ _ e => e⟩ (fun i j => i ≤ j)
    · exact fun l _ t => Nat.le_trans l t
    · exact fun n => ⟨n,Nat.le_refl n,Nat.not_succ_le_self n⟩

end Preimage

#print axioms Preimage.HasCopy
#print axioms Preimage.ProperSteps
#print axioms Preimage.Narrow
#print axioms Preimage.mark
#print axioms Preimage.copies
#print axioms Preimage.strictSamples
#print axioms Preimage.narrowSuffices
#print axioms Preimage.asPrinted
#print axioms Preimage.cbNarrow
