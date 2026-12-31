import CostBound
/-! All unrestricted and all finite successes are attained at their specified prices. Even intermediate colour tests give the same table. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X Y : Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
variable {T : Y → Y} {v : P → Y} {L : Set Y} {c : Y → X}
variable {q : P} {j : P → Baire} {n m : ℕ} {y : ℕ → X} {D : Set X}
variable {S : Set (P × (ℕ → X))} {F : ℕ → Set (P × (ℕ → X))}
variable [Layout] {f : Hue → X × Hue} {u : P → Tape} {b : Word} {K : Set Tape}

theorem pay_full (h : Continuous f) (e : Surjective f)
    (a : labelledLists (addRow b j) u f (priced S F)) (l : (q,y) ∈ S) :
    Chorus.found nextBit (u q) (colourTest torch (readValue f) (spread y)) := by
  let D := (Prod.fst : X × Hue → X) ⁻¹' spread y
  have d : IsClosed D := isClosed_closure.preimage continuous_fst
  have t : range (numbered y) ⊆ f '' (f ⁻¹' D) := by
    rw [image_preimage_eq _ e]
    exact range_subset_iff.mpr fun i => subset_closure (mem_range_self i)
  obtain ⟨g,_,_,_,w,m,k⟩ := on_track a (present_all l F) (d.preimage h) t
  refine ⟨_,fun i r => ⟨m (image_subset_range _ _ r),?_⟩,k⟩
  obtain ⟨z,p,rfl⟩ := r
  exact show (decoded f (g z)).1 ∈ spread y by rw [w z];exact p

theorem pay_finite (e : Surjective f) (h : jointLaw S F)
    (a : labelledLists (addRow b j) u f (priced S F)) (l : (q,y) ∈ F n) :
    finiteTest nextBit (u q) (colourTest torch (readValue f) (spread y)) n := by
  obtain ⟨x,d,w⟩ := ((h.2.2.2.2 n).2.2 _ _).mp l
  choose o v using fun i => e (numberedTuple x i)
  have t : range (cyclical (numberedTuple x)) ⊆ f '' range o := by
    rintro _ ⟨i,rfl⟩
    exact ⟨o _,mem_range_self _,v (cycleIndex n i)⟩
  obtain ⟨g,_,_,_,p,m,k⟩ := on_track a (present_tuple w) (finite_range o).isClosed t
  refine ⟨g ∘ o,?_⟩
  rw [range_comp]
  refine ⟨fun i r => ⟨m (image_subset_range _ _ r),?_⟩,k⟩
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := r
  exact show (decoded f (g (o i))).1 ∈ spread y by rw [p _,v];exact d (mem_range_self i)

def betweenTests (b : Word) (f : Hue → X × Hue) (O : Set X → Set Tape) :=
  ∀ D, colourTest torch (readValue f) D ⊆ O D ∧ O D ⊆ lenient b f D

theorem all_prices [T1Space X] (h : Continuous f) (e : Surjective f) (r : jointLaw S F)
    (a : labelledLists (addRow b j) u f (priced S F))
    {O : Set X → Set Tape} (l : betweenTests b f O) : asksTogether nextBit u O S F := by
  intro p y
  obtain ⟨v,w⟩ := l (spread y)
  refine ⟨⟨?_,?_⟩,fun n => ⟨?_,?_⟩⟩
  · rintro ⟨K,d,m⟩
    exact full_price r a ⟨K,d.trans w,m⟩
  · intro t
    obtain ⟨K,d,m⟩ := pay_full h e a t
    exact ⟨K,d.trans v,m⟩
  · rintro ⟨z,d,m⟩
    exact short_price r a ⟨z,d.trans w,m⟩
  · intro t
    obtain ⟨z,d,m⟩ := pay_finite e r a t
    exact ⟨z,d.trans v,m⟩
end
end Lens

#print axioms Lens.pay_full
#print axioms Lens.pay_finite
#print axioms Lens.all_prices
