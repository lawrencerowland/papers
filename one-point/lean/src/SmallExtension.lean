import ExtraReport
/-! If the old machine is minimal and one orbit avoids the ambiguous reading then the extension is minimal. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Chorus
variable {X : Type} [TopologicalSpace X] {T : X → X} {a x y : X} {f : X → Bool} {K : Set X}
variable {n : ℕ}
variable [CompactSpace X] [T2Space X]

instance extension_compact (T : X → X) (f : X → Bool) (a : X) :
    CompactSpace (Extension T f a) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

def regularLift (f : X → Bool) (b : x ∈ avoids T a) : Extension T f a :=
  ⟨extra T f x,subset_closure (mem_image_of_mem _ b)⟩

theorem forget_onto (m : Minimal T) (f : X → Bool) (b : x ∈ avoids T a) :
    Surjective (forgetBit (T:=T) (f:=f) (a:=a)) := by
  let S := range (forgetBit (T:=T) (f:=f) (a:=a))
  have l : IsClosed S := (isCompact_range forgetBit_cont).isClosed
  intro y
  by_contra h
  obtain ⟨n,_,e⟩ := m x _ l.isOpen_compl ⟨y,h⟩
  have d : T^[n] x ∈ avoids T a := by
    intro i
    rw [←iterate_add_apply]
    exact b _
  exact e ⟨regularLift f d,rfl⟩

theorem extra_minimal (c : Continuous T) (m : Minimal T) (l : quietOff f a) :
    Minimal (go c f a) := by
  rintro x W o ⟨y,g⟩
  obtain ⟨V,u,rfl⟩ := isOpen_induced_iff.mp o
  obtain ⟨_,b,z,d,rfl⟩ := mem_closure_iff.mp y.property _ u g
  let D := (forgetBit '' ((Subtype.val ⁻¹' V : Set (Extension T f a))ᶜ))ᶜ
  have p : IsOpen D := (o.isClosed_compl.isCompact.image forgetBit_cont).isClosed.isOpen_compl
  have v : z ∈ D := by
    rintro ⟨w,q,r⟩
    have e : regularLift f d = w := single_above c l d r.symm
    exact q (e ▸ (show regularLift f d ∈ (Subtype.val ⁻¹' V : Set (Extension T f a)) from b))
  obtain ⟨n,h,e⟩ := m (forgetBit x) D p ⟨z,v⟩
  refine ⟨n,h,?_⟩
  rw [← (forgetBit_comm c f a).iterate_right] at e
  exact by_contra fun d => e (mem_image_of_mem _ d)

theorem away_positive (c : Continuous T) (l : quietOff f a) {y z : Extension T f a}
    (p : ∀ i : ℕ, 0 < i → T^[i] (forgetBit y) ≠ a) (e : forgetBit y = forgetBit z) :
    go c f a y = go c f a z := by
  apply single_above c l
  · intro i
    exact p (i+1) (Nat.succ_pos _)
  · exact congrArg T e
end
end Lens

#print axioms Lens.forget_onto
#print axioms Lens.extra_minimal
#print axioms Lens.away_positive
