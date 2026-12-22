import Strict

/- For a single map, a simultaneous lift is equivalent to a Boolean
   left inverse to pullback. A continuous lift can always be built
   from its values on principal ultrafilters. No Stone compactness
   is assumed. -/
namespace Preimage
variable {X I : Type}

def SectionOf (f : X → I) (S : Family I → Family X) :=
  ∀ V, Ultra V → Ultra (S V) ∧ Above f (S V) V

def Retraction (f : X → I) (T : SubsetOf X → SubsetOf I) :=
  (∀ p q, T (fun x => p x ∧ q x) = fun i => T p i ∧ T q i) ∧
  (∀ p, T (fun x => ¬p x) = fun i => ¬T p i) ∧
  (∀ r, T (fun x => r (f x)) = r)

def restriction (S : Family I → Family X) (i : I) : Family X := S (atPoint i)
def Concentrates (f : X → I) (L : I → Family X) :=
  ∀ i, Ultra (L i) ∧ L i (fibre f i)

theorem fromSection {f : X → I} {S : Family I → Family X} (s : SectionOf f S) :
    Concentrates f (restriction S) := by
  intro i
  obtain ⟨u,a⟩ := s _ (principal i)
  exact ⟨u,a (fun j => j = i) rfl⟩

theorem sectionOfVotes {f : X → I} {L : I → Family X}
    (v : Concentrates f L) : SectionOf f (combine L) := by
  intro V t
  refine ⟨sumUltra t (fun i => (v i).1),?_⟩
  intro q h
  exact t.up h (fun i a => (v i).1.up (v i).2 (fun x eq => eq.symm ▸ a))

theorem retractOfVotes (em : EM) {f : X → I} {L : I → Family X}
    (v : Concentrates f L) : Retraction f (table L) := by
  refine ⟨?_,?_,?_⟩
  · intro p q
    funext i
    exact propext ((v i).1.both p q)
  · intro p
    funext i
    exact propext ((v i).1.neg p)
  · intro r
    funext i
    exact propext (fibreRead em (v i).1 (v i).2 r)

theorem ofRetraction {f : X → I} {T : SubsetOf X → SubsetOf I}
    (r : Retraction f T) : Concentrates f (fun i p => T p i) := by
  obtain ⟨m,n,b⟩ := r
  intro i
  constructor
  · constructor
    · intro p q w k
      have e : (fun x => p x ∧ q x) = p :=
        funext (fun x => propext ⟨And.left,fun t => ⟨t,k x t⟩⟩)
      have u := congrFun (m p q) i
      rw [e] at u
      exact ((iff_of_eq u).mp w).2
    · intro p q a t
      exact (iff_of_eq (congrFun (m p q) i)).mpr ⟨a,t⟩
    · exact fun p => iff_of_eq (congrFun (n p) i)
  · exact (iff_of_eq (congrFun (b (fun j => j = i)) i)).mpr rfl

theorem fixedMap (em : EM) (f : X → I) :
    (∃ S, SectionOf f S) ↔ ∃ T, Retraction f T :=
  ⟨fun ⟨_,s⟩ => ⟨_,retractOfVotes em (fromSection s)⟩,
   fun ⟨_,t⟩ => ⟨_,sectionOfVotes (ofRetraction t)⟩⟩

/- Continuity for the topology with basic neighbourhoods [q] = {V | V q}.
   The value on a named subset is fixed on a basic neighbourhood.
   This covers both bits; complement is also an available predicate. -/
def Continuous (S : Family I → Family X) :=
  ∀ V, Ultra V → ∀ p, ∃ q, V q ∧ ∀ W, Ultra W → W q → (S W p ↔ S V p)

theorem continuousSum (em : EM) (L : I → Family X) : Continuous (combine L) := by
  intro V v p
  rcases em (V (table L p)) with yes | no
  · exact ⟨_,yes,fun _ _ h => ⟨fun _ => yes,fun _ => h⟩⟩
  · refine ⟨_,(v.neg _).mpr no,?_⟩
    intro W w h
    exact ⟨fun t => ((w.neg _).mp h t).elim,fun t => (no t).elim⟩

theorem determined (em : EM) {S : Family I → Family X} (c : Continuous S)
    {V : Family I} (u : Ultra V) : S V = combine (restriction S) V := by
  funext p
  obtain ⟨q,k,t⟩ := c V u p
  apply propext
  constructor
  · intro h
    exact u.up k (fun i a => (t _ (principal i) a).mpr h)
  · intro h
    obtain ⟨i,a,b⟩ := u.some em (u.meet k h)
    exact (t _ (principal i) a).mp b

theorem regularise (em : EM) {S : Family I → Family X} {f : X → I} (s : SectionOf f S) :
    ∃ D, SectionOf f D ∧ Continuous D ∧ ∀ i, D (atPoint i) = S (atPoint i) :=
  ⟨_,sectionOfVotes (fromSection s),continuousSum em _,fun _ => rfl⟩

theorem cbContinuous (em : EM) :
    CBPI ↔ FreeNat ∧ ∀ (X : Type) (f : X → Nat), Onto f →
      ∃ D, SectionOf f D ∧ Continuous D := by
  constructor
  · intro cb
    refine ⟨nattails (cb Nat),?_⟩
    intro X f h
    obtain ⟨S,t⟩ := (simultaneousPrice.mp cb).1 X f h
    obtain ⟨D,v,c,_⟩ := regularise em (f := f) t
    exact ⟨_,v,c⟩
  · rintro ⟨u,q⟩
    apply simultaneousPrice.mpr
    refine ⟨?_,u⟩
    intro X f h
    obtain ⟨D,s,_⟩ := q X f h
    exact ⟨_,s⟩

end Preimage

#print axioms Preimage.SectionOf
#print axioms Preimage.Retraction
#print axioms Preimage.restriction
#print axioms Preimage.Concentrates
#print axioms Preimage.fromSection
#print axioms Preimage.sectionOfVotes
#print axioms Preimage.retractOfVotes
#print axioms Preimage.ofRetraction
#print axioms Preimage.fixedMap
#print axioms Preimage.Continuous
#print axioms Preimage.continuousSum
#print axioms Preimage.determined
#print axioms Preimage.regularise
#print axioms Preimage.cbContinuous
