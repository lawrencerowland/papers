import FibreVotes

/- Herrlich, Howard and Keremedis, On preimages of ultrafilters in ZF
   (2016), Question 1, p. 245. A positive implication by a sum of
   ultrafilters. No priority claim. One assignment to the fibres of
   f suffices for all input ultrafilters simultaneously. -/
namespace Preimage
variable {X I : Type}
def Onto (f : X → I) := ∀ i, ∃ x, f x = i
def fibre (f : X → I) (i : I) (x : X) := f x = i
def table (L : I → Family X) (p : SubsetOf X) (i : I) := L i p
def combine (L : I → Family X) (V : Family I) : Family X := fun p => V (table L p)
def Above (f : X → I) (U : Family X) (V : Family I) :=
  ∀ q, V q → U (fun x => q (f x))

def PUUomega : Prop :=
  ∀ (X : Type) (f : X → Nat), Onto f → ∀ V, Ultra V → ∃ U, Ultra U ∧ Above f U V

theorem sumUltra {V : Family I} (v : Ultra V) {L : I → Family X}
    (h : ∀ i, Ultra (L i)) : Ultra (combine L V) := by
  constructor
  · intro p q a t
    exact v.up a (fun i z => (h i).up z t)
  · intro p q a b
    exact v.up (v.meet a b) (fun i z => (h i).meet z.1 z.2)
  · intro p
    exact (v.eqv (p := table L (fun x => ¬ p x)) (q := fun i => ¬ L i p)
      (fun i => (h i).neg p)).trans (v.neg _)

theorem fibreRead (em : EM) {U : Family X} (u : Ultra U) {f : X → I} {i}
    (onFibre : U (fibre f i)) (q : SubsetOf I) :
    U (fun x => q (f x)) ↔ q i := by
  constructor
  · intro yes
    -- Use nonemptiness only to deduce q i once one can test its negation.
    have ne : ¬¬ q i := by
      intro no
      apply u.empty
      exact u.up (u.meet onFibre yes) (fun _ r => no (r.1 ▸ r.2))
    exact em.dne ne
  · intro t
    exact u.up onFibre (fun _ r => r.symm ▸ t)

theorem oneTable (em : EM) {f : X → I} (h : Supported (fibre f)) :
    ∃ L : I → Family X, ∀ V : Family I, Ultra V →
       Ultra (combine L V) ∧ push f (combine L V) = V := by
  obtain ⟨L,k⟩ := h
  refine ⟨L,fun V v => ⟨sumUltra v (fun i => (k i).1),?_⟩⟩
  funext q
  exact propext (v.eqv (fun i => fibreRead em (k i).1 (k i).2 q))

theorem simultaneousLifts (h : Simultaneous) : PUUomega := by
  intro X f onto V v
  obtain ⟨L,k⟩ := h X (fibre f) onto
  refine ⟨_,sumUltra v (fun i => (k i).1),?_⟩
  intro q t
  apply v.up t
  intro i y
  exact (k i).1.up (k i).2 (fun x r => r.symm ▸ y)

theorem questionOne (cb : CBPI) : PUUomega :=
  simultaneousLifts (theorem4iii cb)

end Preimage

#print axioms Preimage.Onto
#print axioms Preimage.fibre
#print axioms Preimage.table
#print axioms Preimage.combine
#print axioms Preimage.Above
#print axioms Preimage.PUUomega
#print axioms Preimage.sumUltra
#print axioms Preimage.fibreRead
#print axioms Preimage.oneTable
#print axioms Preimage.simultaneousLifts
#print axioms Preimage.questionOne
