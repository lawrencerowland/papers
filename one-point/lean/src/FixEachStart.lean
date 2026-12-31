import ClosureInAnySize
import EachIdeal
/-! Every minimal point is fixed by an idempotent in each minimal left ideal, giving the algebraic return test. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {A : Dates}

theorem fixed_in_each (c : Continuous T) (m : Minimal T) (x : X) (l : Inside.minimalLeft L) :
    ∃ p ∈ L, p+p=p ∧ travel T p x = x := by
  have a := carries_self c m x
  have b : inspections T x {x} {x} :=
    finite_parties c fun _ h => exact_land c a h
  obtain ⟨p,d,e,h⟩ := each_landing c isClosed_singleton Subset.rfl b l
  exact ⟨p,d,e,h.1⟩

theorem hit_open (o : IsOpen U) (f : travel T p x ∈ U) :
    positiveDates (Diary T x U) ∈ p := by
  have h : ∀ᶠ n : ℕ+ in p, T^[n.val] x ∈ U :=
    travel_at T p x (o.mem_nhds f)
  exact h.mono fun n b => ⟨n.property,b⟩

theorem via_f_of_return (h : A ∈ central) : Inside.RightSide.via_f (positiveDates A) := by
  obtain ⟨Y,i,j,r,F,d,m,y,V,o,v,g⟩ := h
  obtain ⟨M,_,b⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
    ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
  obtain ⟨p,l,e,f⟩ := fixed_in_each d m y b
  refine ⟨positiveDates (Diary F y V),fun t u => g _ t.property u.2,M,b,p,l,e,
    hit_open o (f.symm ▸ v : travel F p y ∈ V),?_⟩
  intro a z q s
  have w := congrFun (congrArg (travel F) s) y
  rw [travel_add d,travel_add d,comp_apply,comp_apply,f,travel_pure] at w
  exact hit_open o (w ▸ z.2)
end
end Lens

#print axioms Lens.fixed_in_each
#print axioms Lens.hit_open
#print axioms Lens.via_f_of_return
