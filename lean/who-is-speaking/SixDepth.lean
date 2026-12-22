import LastStep
import Anywhere

/- Relate a bound on an actual population to the original class of
   arbitrary models satisfying the six premises. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {N : Nat} {p : Phrase}

theorem sixDepthBound (em : EM) (m e h k : Nat) :
    (∀ q, fits m e h k q → (∃ n, atSize n q) → atSize (allowance m e h k) q) ∧
    (∃ q, fits m e h k q ∧ atSize (allowance m e h k) q ∧
      ∀ n, atSize n q → allowance m e h k ≤ n) := by
  obtain ⟨f,q,b,g,u⟩ := depthBound em m e h k
  refine ⟨?_,q,b,(boundedTransfer em _ _).mpr g,
    fun n t => u n ((boundedTransfer em _ _).mp t)⟩
  rintro w y ⟨n,l⟩
  exact (boundedTransfer em _ _).mpr (f w y ⟨n,(boundedTransfer em _ _).mp l⟩)

theorem agreeAll (em : EM) (a : uses m p) (b : uses m q)
    (h : ∀ (r : Table (Sign m)) s, Legal r → r.present s → (eval r p s ↔ eval r q s)) :
    synonymous p q := by
  intro D W M t V i x j
  obtain ⟨f,_,g⟩ := forcedFrame em t
  have u := acceptsHere g.2.1 i
  have l := legalChart em u.1 u.2 m (fun n y => V n y i)
  rw [f]
  exact (codeTruth em g V p a i x j).trans
    ((h _ _ l ⟨x,j,rfl⟩).trans (codeTruth em g V q b i x j).symm)

theorem agreeAt (em : EM) (l : Legal r) (g : r.chosen.wins) (z : r.present s)
    (a : uses m p) (b : uses m q) (w : synonymous p q) :
    eval r p s ↔ eval r q s := by
  exact atSign em ⟨l,.inl g⟩ z a b (fun {_ _ A P} h => w (here A P) h)

theorem sameSizes (w : synonymous p q) : short N p ↔ short N q := by
  constructor
  · rintro ⟨D,I,A,P,V,i,x,l,b,f,z,v,c,n⟩
    exact ⟨D,I,A,P,V,i,x,l,b,f,z,(w _ f V i x z).mp v,c,n⟩
  · rintro ⟨D,I,A,P,V,i,x,l,b,f,z,v,c,n⟩
    exact ⟨D,I,A,P,V,i,x,l,b,f,z,(w _ f V i x z).mpr v,c,n⟩

theorem methodFree (em : EM) (m p u r a : Nat) :
    synonymous (requireAll m p r a) (requireAll m u r a) :=
  agreeAll em (accounts _ _ _ _).1 (accounts _ _ _ _).1
    (fun _ s l b => (listMeaning em l p r a s b).trans (listMeaning em l u r a s b).symm)

end Cell

#print axioms Cell.sixDepthBound
#print axioms Cell.agreeAll
#print axioms Cell.agreeAt
#print axioms Cell.sameSizes
#print axioms Cell.methodFree
