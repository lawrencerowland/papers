import OtherCopy
import SingleTile
/-! The factor two holds for every start in this subshift, including limits of shifts. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {w : Word} {m n i j k d t : ℕ} {x y : Orbit.Phase w}
variable {F : Finset (Orbit.Phase w)} {K U : Set (Orbit.Phase w)}
variable {L R : Set Inside.Beta} {p : Inside.Beta}

theorem two_needed (a : boundedTiles w d) (l : y ∈ phasePowers x) (e : y ≠ x) :
    2 ≤ d := by
  by_contra! u
  apply e
  apply Subtype.ext
  funext i
  obtain ⟨m,b,v,h⟩ := a i
  have p := Nat.zero_lt_of_lt b
  obtain ⟨t,g⟩ := powers_see l p (i+1)
  obtain ⟨k,j⟩ := x.property (m*t+i+1)
  let r := (k+i)/m
  let z := (k+i)%m
  have q := Nat.div_add_mod (k+i) m
  have f : z < m := Nat.mod_lt _ p
  obtain ⟨y,w'⟩ := h r
  obtain ⟨x',w''⟩ := h (t+r)
  have eq : x'=y := Fin.ext (by omega)
  have eq' : k+(m*t+i) = m*(t+r)+z := by
    rw [Nat.mul_add]
    dsimp only [r,z]
    omega
  rw [g i (Nat.lt_succ_self _),j _ (by omega),j i (Nat.lt_succ_of_le (Nat.le_add_left _ _)),eq',w'' _ f,eq]
  exact (w' _ f).symm.trans (congrArg w q)

theorem anywhere_bound (a : boundedTiles w d) (r : Uniform w) (l : x ∉ F)
    (h : irredundant Orbit.step x (F : Set _)) : 2*F.card ≤ d := by
  by_cases z : ∃ y, (↑F : Set (Orbit.Phase w)) = {y}
  · obtain ⟨y,e⟩ := z
    have g : y ∈ F := e.symm.subset (mem_singleton _)
    have v : 2 ≤ d := two_needed a (tile_position h g) (fun b => l (b ▸ g))
    have p : F = {y} := Finset.coe_injective (by rw [e,Finset.coe_singleton])
    simpa only [p,Finset.card_singleton,mul_one] using v
  push_neg at z
  obtain ⟨L,_,u⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
    ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
  obtain ⟨p,v,e,y⟩ := fixed_in_each (Orbit.cont w) (Orbit.minimal r) x u
  let f := travel (@Orbit.step w) p
  have b := tile_position h
  have i : InjOn f ↑F := finite_separated (Orbit.cont w) F.finite_toSet h _ (travel_in _ _)
  have j : Disjoint F (F.image f) := by
    rw [←Finset.disjoint_coe,Finset.coe_image]
    exact disjoint_second (Orbit.cont w) u v e y F.finite_toSet h l
  have t : (↑(F ∪ F.image f) : Set _) ⊆ phasePowers x := by
    rw [Finset.coe_union,Finset.coe_image]
    refine union_subset b ?_
    rintro _ ⟨z,q,rfl⟩ m l
    exact power_incl (Orbit.cont w) (b q _ l) (travel_power e l _ _)
  have w' : survives (↑(F ∪ F.image f) : Set (Orbit.Phase w)) := by
    rw [Finset.coe_union,Finset.coe_image]
    exact second_survives (Orbit.cont w) (Orbit.minimal r) u v e y F.finite_toSet h z
  have q := tile_bound a t w'
  rwa [Finset.card_union_of_disjoint j,Finset.card_image_of_injOn i,←two_mul] at q
end
end Lens

#print axioms Lens.two_needed
#print axioms Lens.anywhere_bound
