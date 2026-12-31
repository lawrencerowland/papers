import GridAnswer
/-! For an irredundant finite plan excluding a uniformly recurrent start, projection by any minimal idempotent fixing that start gives a disjoint copy. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

theorem fixed_apart (c : Continuous T) (l : Inside.minimalLeft L) (v : p ∈ L)
    (a : travel T p x = x) (b : travel T p y = y) (h : meetAt T x y) : x = y := by
  obtain ⟨f,d,e⟩ := h
  rcases lift_time d with rfl|⟨q,rfl⟩
  · exact e
  obtain ⟨r,j⟩ := show p ∈ range (fun s : Inside.Beta => s+(q+p)) by
    rw [Inside.fill l (l.1.2 q _ v)]
    exact v
  have w : travel T (r+(q+p)) x = travel T (r+(q+p)) y := by
    rw [travel_add c,travel_add c,comp_apply,comp_apply,comp_apply,comp_apply,a,b,e]
  change r+(q+p) = p at j
  rwa [j,a,b] at w

theorem disjoint_second (c : Continuous T) (l : Inside.minimalLeft L)
    (v : p ∈ L) (e : p+p=p) (a : travel T p x = x)
    (b : K.Finite) (h : irredundant T x K) (d : x ∉ K) :
    Disjoint K (travel T p '' K) := by
  apply Set.disjoint_left.mpr
  rintro _ u ⟨y,t,rfl⟩
  have r : travel T p (travel T p y) = travel T p y := congrFun (travel_idem c e) y
  have w := finite_separated c b h _ (travel_in T p) u t r
  have z := fixed_apart c l v a w (finite_meets c b h y t)
  exact d (z.symm ▸ t)
end
end Lens

#print axioms Lens.fixed_apart
#print axioms Lens.disjoint_second
