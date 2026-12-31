import EachIdeal
/-! An intersection of a minimal left ideal and a minimal right ideal contains an idempotent. Right ideals have the opposite units to the left ideals. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {p q r : Inside.Beta} {L M : Set Inside.Beta} {A : Dates} {S : Inside.Days} {a b : ℕ+}

theorem right_all (w : Inside.RightSide.minimalRight R) (h : p ∈ R) :
    range (fun r => p+r) = R := by
  apply w.2
  · refine ⟨⟨_,p,rfl⟩,?_⟩
    rintro _ ⟨s,rfl⟩ v
    exact ⟨s+v,(add_assoc _ _ _).symm⟩
  exact range_subset_iff.mpr (w.1.2 _ h)

theorem left_unit (w : Inside.RightSide.minimalRight R)
    (h : p ∈ R) (e : p+p=p) (g : q ∈ R) : p+q=q := by
  rw [←right_all w h] at g
  obtain ⟨r,rfl⟩ := g
  rw [←add_assoc,e]

theorem ideal_cross (w : Inside.RightSide.minimalRight R) (v : Inside.minimalLeft L) :
    ∃ q ∈ R, q ∈ L ∧ q+q=q := by
  obtain ⟨a,b⟩ := w.1.1
  obtain ⟨p,h,e⟩ := Inside.take_idempotent v
  let u := a+p
  have t : u ∈ L := v.1.2 _ _ h
  have d : u ∈ R := w.1.2 _ b _
  obtain ⟨z,r⟩ := show p ∈ range (fun q => q+(p+u)) by
    rw [Inside.fill v (v.1.2 p _ t)]
    exact h
  have g : z+p+u = p := (add_assoc _ _ _).trans r
  refine ⟨u+(z+p),w.1.2 _ d _,v.1.2 _ _ (v.1.2 z _ h),?_⟩
  rw [←add_assoc _ _ (z+p),add_assoc u (z+p) u,g,Inside.right_unit v h e t]

theorem left_extension (w : Inside.RightSide.minimalRight R) (h : q ∈ R) :
    ∃ L, Inside.minimalLeft L ∧ q ∈ L := by
  obtain ⟨L,_,v⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
    ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
  obtain ⟨p,b,l,e⟩ := ideal_cross w v
  let M := (· + q) '' L
  have d : q ∈ M := ⟨_,l,left_unit w b e h⟩
  refine ⟨M,⟨⟨⟨q,d⟩,?_⟩,?_⟩,d⟩
  · rintro r _ ⟨s,a,rfl⟩
    exact ⟨r+s,v.1.2 r _ a,add_assoc _ _ _⟩
  intro D u g
  obtain ⟨s,r⟩ := u.1
  obtain ⟨t,a,rfl⟩ := g r
  refine Subset.antisymm g ?_
  rintro _ ⟨z,i,rfl⟩
  rw [←Inside.fill v a] at i
  obtain ⟨y,rfl⟩ := i
  change y+t+q ∈ D
  rw [add_assoc]
  exact u.2 _ _ r
end
end Lens

#print axioms Lens.right_all
#print axioms Lens.left_unit
#print axioms Lens.ideal_cross
#print axioms Lens.left_extension
