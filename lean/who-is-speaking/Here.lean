import OnePerson
import Sections

/- Meydanoğlu, Mixed Cardinalities, §4. Here the actual sets are
   prescribed and may overlap. We work on the ambient domain and
   require the local ultrafilter to accept the actual population.
   This is equivalent to using ultrafilters on the populations. -/
namespace Plan
open TheoremIV Preimage
variable {X I : Type}

abbrev Rule (X I : Type) := Property X I → I → Prop
def Suitable (A : I → SubsetOf X) (L : I → Family X) :=
  ∀ i, Ultra (L i) ∧ L i (A i)
def here (A : I → SubsetOf X) (P : Rule X I) : Model X I :=
  ⟨Eq,fun x i => A i x,P⟩
def Full (A : I → SubsetOf X) (P : Rule X I) :=
  B (here A P) ∧ Laws (here A P) ∧ Ax3 (here A P)
def askHere (L : I → Family X) : Rule X I := fun Z i => L i (fun x => Z x i)
def record (P : Rule X I) (i : I) : Family X := fun S => P (fun x _ => S x) i

variable {P : Rule X I} {A : I → SubsetOf X} {L : I → Family X}

theorem acceptsHere (a : Laws (here A P)) : Suitable A (record P) := by
  intro i
  have u : Ultra (record P i) := (votes a i).pushes Prod.fst
  refine ⟨u,a.larger i _ _ u.top ?_⟩
  intro j t x e _
  change i = j at t
  subst j
  exact e

theorem restoreHere (a : Laws (here A P)) : askHere (record P) = P := by
  funext Z i
  apply propext
  constructor
  · intro h
    apply a.larger i (fun x _ => Z x i) Z h
    intro j t x _ k
    change i = j at t
    subst j
    exact k
  · intro h
    apply a.larger i Z (fun x _ => Z x i) h
    intro j t x _ k
    change i = j at t
    subst j
    exact k

theorem makeHere (l : Suitable A L) : Full A (askHere L) := by
  refine ⟨fun _ _ t => Eq.symm t,⟨?_,?_,?_,?_⟩,?_⟩
  · exact fun i _ _ h k => (l i).1.meet h k
  · exact fun i _ => ((l i).1.neg _).symm
  · intro i Z h j t
    change i = j at t
    subst j
    exact h
  · intro i Z Y h g
    exact (l i).1.up ((l i).1.meet (l i).2 h) (fun x t => g i rfl x t.1 t.2)
  · intro i
    apply (l i).1.up (l i).2
    intro x e Z ess j t
    change i = j at t
    subst j
    exact ⟨x,e,ess.1⟩

theorem hereExact : (∃ P, Full A P) ↔ Supported A :=
  ⟨fun ⟨_,_,a,_⟩ => ⟨_,acceptsHere a⟩,fun ⟨_,h⟩ => ⟨_,makeHere h⟩⟩

theorem hereBearer (em : EM) (l : Suitable A L) (i : I) (x : X) :
    G (here A (askHere L)) x i ↔ L i (fun y => y = x) := by
  constructor
  · intro g
    apply em.dne
    intro no
    exact g (fun y _ => ¬ y = x) (((l i).1.neg _).mpr no) rfl
  · intro s Z h
    obtain ⟨_,rfl,w⟩ := (l i).1.some em ((l i).1.meet s h)
    exact w

theorem hereIV (em : EM) (l : Suitable A L) (i : I) :
    Th4 (here A (askHere L)) i ↔ Principal (L i) := by
  constructor
  · rintro ⟨j,t,x,_,g⟩
    change i = j at t
    subst j
    exact ⟨x,(hereBearer em l i x).mp g⟩
  · rintro ⟨x,s⟩
    obtain ⟨y,t,c⟩ := (l i).1.some em ((l i).1.meet s (l i).2)
    have b : A i x := t ▸ c
    exact ⟨i,rfl,x,b,(hereBearer em l i x).mpr s⟩

end Plan

#print axioms Plan.Rule
#print axioms Plan.Suitable
#print axioms Plan.here
#print axioms Plan.Full
#print axioms Plan.askHere
#print axioms Plan.record
#print axioms Plan.acceptsHere
#print axioms Plan.restoreHere
#print axioms Plan.makeHere
#print axioms Plan.hereExact
#print axioms Plan.hereBearer
#print axioms Plan.hereIV
