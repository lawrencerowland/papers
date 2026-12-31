import Representing
/-! The settings work for every allowed set and every finite bound, keeping the same readout throughout. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {j : P → Baire}
variable {R : Set (P × (ℕ → X))} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape} {K : Set Tape} {V : Set Hue} {y : ℕ → X}

def restricted (c : Hue → X) (D : Set X) := halfLight ∩ outputOf c ⁻¹' D

theorem permitted_lists [T2Space X] (a : realisesLists u c R) (h : Continuous c) (e : Surjective c)
    (q : P) (D : Set X) :
    Chorus.found nextBit (u q) (restricted c D) ↔
    ∃ y, (q,y) ∈ R ∧ closure (range y) ⊆ D := by
  constructor
  · rintro ⟨L,b,w⟩
    obtain ⟨y,m,k⟩ := a.1 q L ⟨fun _ f => (b f).1,w⟩
    have s := (w.1.isCompact.image (output_cont h)).isClosed
    exact ⟨_,m,(closure_minimal k s).trans (image_subset_iff.mpr fun _ l => (b l).2)⟩
  · rintro ⟨y,s,d⟩
    have f : range y ⊆ c '' (c ⁻¹' closure (range y)) := by
      rw [image_preimage_eq _ e];exact subset_closure
    obtain ⟨g,_,_,r,b,w⟩ := realise_closed a s (isClosed_closure.preimage h) f
    refine ⟨_,fun y h => ⟨b h,?_⟩,w⟩
    obtain ⟨z,p,rfl⟩ := h
    exact show outputOf c (g z) ∈ D by rw [r z];exact d p

theorem permitted_tuples (a : realisesLists u c R) (e : Surjective c) (q : P) (D : Set X) (n : ℕ) :
    finiteTest nextBit (u q) (restricted c D) n ↔
    ∃ x : Fin (n+1) → X, range x ⊆ D ∧ ∃ y, (q,y) ∈ R ∧ range y ⊆ range x := by
  constructor
  · rintro ⟨z,b,w⟩
    obtain ⟨y,m,k⟩ := a.1 q _ ⟨fun _ f => (b f).1,w⟩
    refine ⟨outputOf c ∘ z,?_,y,m,by rw [range_comp];exact k⟩
    exact range_subset_iff.mpr fun i => (b (mem_range_self i)).2
  · rintro ⟨x,b,y,m,r⟩
    choose l f using fun i => e (x i)
    have v : c '' range l = range x := by rw [← range_comp,show c ∘ l = x from funext f]
    obtain ⟨g,_,_,t,w,k⟩ := realise_closed a m (finite_range l).isClosed (v.symm ▸ r)
    refine ⟨g ∘ l,?_⟩
    rw [range_comp]
    refine ⟨fun y d => ⟨w d,?_⟩,k⟩
    obtain ⟨z,⟨i,rfl⟩,rfl⟩ := d
    exact show outputOf c (g (l i)) ∈ D by rw [t _,f i];exact b (mem_range_self _)
end
end Lens

#print axioms Lens.permitted_lists
#print axioms Lens.permitted_tuples
