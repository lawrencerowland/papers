import Smallest
open Function Set TopologicalSpace
open scoped Classical
noncomputable section
namespace FiniteSums
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {T : X → X} {S : Y → Y} {U : Z → Z} {M N : Set X} {x : X} {y : Y}

/- Lifting a minimal point across a compact extension. The only
   transitivity used is within one fibre. -/
def lifts (p : X → Y) (T : X → X) (S : Y → Y) :=
  Continuous p ∧ Semiconj p T S ∧ ∀ x z, p x = p z →
    ∃ g : X → X, Continuous g ∧ Semiconj g T T ∧ g x = z

theorem upstairs [CompactSpace X] [T2Space X] [T2Space Y] {p : X → Y}
    (d : lifts p T S) (h : lives S (p x)) : lives T x := by
  obtain ⟨M,a,w⟩ := h
  have b : closedSystem T (p ⁻¹' M) := by
    refine ⟨⟨x,w⟩,a.closedPart.closed.preimage d.1,fun z hz => ?_⟩
    change p (T z) ∈ M
    rw [d.2.1 z]
    exact a.closedPart.forward hz
  obtain ⟨N,n,m⟩ := down b
  have o := a.onto m.closedPart d.1 d.2.1 n
  obtain ⟨z,u,k⟩ := (show p x ∈ p '' N from o.symm ▸ w)
  obtain ⟨g,c,f,e⟩ := d.2.2 z x k
  exact ⟨_,m.map c f,⟨z,u,e⟩⟩

def pair (T : X → X) (S : Y → Y) : X × Y → X × Y := fun v => (T v.1,S v.2)

theorem over {p : Y → Z} (d : lifts p S U) (T : X → X) :
    lifts (fun v : X × Y => (v.1,p v.2)) (pair T S) (pair T U) := by
  refine ⟨continuous_fst.prod_mk (d.1.comp continuous_snd),
    (fun v => Prod.ext rfl (d.2.1 v.2)),fun v w e => ?_⟩
  obtain ⟨g,c,f,h⟩ := d.2.2 v.2 w.2 (congrArg Prod.snd e)
  exact ⟨fun v => (v.1,g v.2),continuous_fst.prod_mk (c.comp continuous_snd),
    (fun v => Prod.ext rfl (f v.2)),Prod.ext (show v.1 = w.1 from congrArg (@Prod.fst X Z) e) h⟩

def accompanies (S : Y → Y) :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (T : X → X) (x : X), lives T x → ∀ y : Y, lives (pair T S) (x,y)

theorem singleton_fibre [CompactSpace Y] [T2Space Y] [Subsingleton Y] (S : Y → Y) :
    accompanies S := by
  intro X _ _ _ T x h y
  have p : lifts (Prod.fst : X × Y → X) (pair T S) T := by
    refine ⟨continuous_fst,(fun _ => rfl),fun a b v => ?_⟩
    exact ⟨id,continuous_id,(fun _ => rfl),Prod.ext v (Subsingleton.elim a.2 b.2)⟩
  exact upstairs p h

theorem accompanies.step [CompactSpace Y] [T2Space Y] [T2Space Z] {p : Y → Z}
    (a : accompanies U) (d : lifts p S U) : accompanies S := by
  intro X _ _ _ T x h y
  exact upstairs (over d T) (a X T x h (p y))

end FiniteSums

#print axioms FiniteSums.upstairs
#print axioms FiniteSums.over
#print axioms FiniteSums.singleton_fibre
#print axioms FiniteSums.accompanies.step
