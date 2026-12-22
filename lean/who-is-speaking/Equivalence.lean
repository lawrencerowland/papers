import QuestionOne

/- Recover the converse with the free ultrafilter hypothesis. The map
   used here is genuinely onto, even for a constant list of demands or
   a list which already has a common witness. -/
namespace Preimage

variable {X I : Type}

abbrev Signed (A : I → SubsetOf X) := {p : I × X // A p.1 p.2}
def index (A : I → SubsetOf X) (s : Signed A) := s.val.1
def value (A : I → SubsetOf X) (s : Signed A) := s.val.2

theorem indexOnto (A : I → SubsetOf X) (h : ∀ i, ∃ x, A i x) : Onto (index A) := by
  intro i
  obtain ⟨x,t⟩ := h i
  exact ⟨⟨(i,x),t⟩,rfl⟩

theorem readTags {B : ListOf X} (d : Descending B)
    {U : Family (Signed B)} (u : Ultra U)
    (h : ∀ n, U (fun s => n ≤ index B s)) : Extends B :=
  ⟨_,u.pushes (value B),fun n => u.up (h n) (fun s t => d t (value B s) s.property)⟩

theorem theorem4ii (a : PUUomega) (free : FreeNat) : CBPI := by
  obtain ⟨V,v,tail⟩ := free
  intro X B d k
  obtain ⟨U,u,g⟩ := a _ (index B) (indexOnto _ k) V v
  exact readTags d u (fun n => g _ (tail n))

theorem characterisation : CBPI ↔ PUUomega ∧ FreeNat :=
  ⟨fun cb => ⟨questionOne cb,nattails (cb Nat)⟩,
   fun h => theorem4ii h.1 h.2⟩

/- No points are selected in the reverse direction. A family of fibre
   ultrafilters itself does not entail a family of free ultrafilters. -/
theorem simultaneousIff : CBPI ↔ Simultaneous ∧ FreeNat :=
  ⟨fun cb => ⟨theorem4iii cb,nattails (cb Nat)⟩,
   fun h => theorem4ii (simultaneousLifts h.1) h.2⟩

def SomeLift : Prop :=
  ∀ (X : Type) (f : X → Nat), Onto f → ∃ U, Ultra U ∧ Tails (push f U)

theorem someIff : SomeLift ↔ CBPI := by
  constructor
  · intro g X B d yes
    obtain ⟨U,u,v⟩ := g _ _ (indexOnto _ yes)
    exact readTags d u v.2
  · intro cb X f h
    obtain ⟨V,v,t⟩ := nattails (cb Nat)
    obtain ⟨U,u,g⟩ := questionOne cb _ _ h _ v
    exact ⟨U,u,u.pushes f,fun n => g _ (t n)⟩

def AllAtOnce : Prop :=
  ∀ (X : Type) (f : X → Nat), Onto f →
    ∃ L : Family Nat → Family X, ∀ V, Ultra V → Ultra (L V) ∧ Above f (L V) V

theorem onEveryFibre : AllAtOnce ↔ Simultaneous := by
  constructor
  · intro h X A yes
    obtain ⟨L,k⟩ := h _ _ (indexOnto _ yes)
    refine ⟨fun n => push (value A) (L (atPoint n)),?_⟩
    intro n
    obtain ⟨u,g⟩ := k _ (principal n)
    refine ⟨u.pushes _,?_⟩
    apply u.up (g (fun j => j = n) rfl)
    intro s t
    change index A s = n at t
    exact t ▸ (show A (index A s) (value A s) from s.property)
  · intro h X f onto
    obtain ⟨L,k⟩ := h X (fibre f) onto
    refine ⟨combine L,fun V v => ⟨sumUltra v (fun i => (k i).1),?_⟩⟩
    intro q t
    apply v.up t
    intro i y
    exact (k i).1.up (k i).2 (fun x r => r.symm ▸ y)

theorem simultaneousPrice : CBPI ↔ AllAtOnce ∧ FreeNat :=
  simultaneousIff.trans (and_congr onEveryFibre.symm Iff.rfl)

end Preimage

#print axioms Preimage.Signed
#print axioms Preimage.index
#print axioms Preimage.value
#print axioms Preimage.indexOnto
#print axioms Preimage.readTags
#print axioms Preimage.theorem4ii
#print axioms Preimage.characterisation
#print axioms Preimage.simultaneousIff
#print axioms Preimage.SomeLift
#print axioms Preimage.someIff
#print axioms Preimage.AllAtOnce
#print axioms Preimage.onEveryFibre
#print axioms Preimage.simultaneousPrice
