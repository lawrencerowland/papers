import ApproachBelow
/-! An intrinsic finite cost for an open target. Every proximal clopen resolution gives exactly this price, for any lift of the starting point. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S : Y → Y}
variable {f : X → Y} {L D : Set Y}
open Chorus

theorem inside_costs (c : Continuous T) (s : Continuous S) (o : IsOpen D)
    (a : Continuous f) (w : Semiconj f T S) (b : proximalFibres T f)
    (d : IsClosed U) (e : f ⁻¹' D ⊆ U) (h : entryCost S (f x) D n) :
    finiteTest T x U n := by
  obtain ⟨y,_,g,u⟩ := h
  obtain ⟨K,l,p⟩ := pare (above_visits s o g u c)
  have q := l.trans (inside_visits a w g.1 d e)
  have r : f '' K ⊆ range y := image_subset_iff.mpr (q.trans (inter_subset_right _ _))
  exact within_budget r (finite_marks_survive c p b ((finite_range _).subset r))
    p.1 (q.trans (inter_subset_left _ _))

theorem outside_costs (s : Continuous S) (m : Minimal S) (o : IsOpen D)
    (a : Continuous f) (w : Semiconj f T S)
    (l : IsOpen U) (g : U ⊆ f ⁻¹' closure D) (h : finiteTest T x U n) :
    entryCost S (f x) D n := by
  obtain ⟨y,e,d⟩ := h
  refine ⟨f ∘ y,?_⟩
  rw [range_comp]
  exact ⟨image_subset_iff.mpr (e.trans g),down a w d,
    approach_down s m o a w l g d e ((finite_range y).image f)⟩

theorem resolution_price (c : Continuous T) (s : Continuous S) (m : Minimal S) (o : IsOpen D)
    (a : Continuous f) (w : Semiconj f T S) (b : proximalFibres T f)
    (l : IsClopen U) (e : f ⁻¹' D ⊆ U) (g : U ⊆ f ⁻¹' closure D) (x : X) (n : ℕ) :
    finiteTest T x U n ↔ entryCost S (f x) D n :=
  ⟨outside_costs s m o a w l.2 g,inside_costs c s o a w b l.1 e⟩

theorem resolution_answer (c : Continuous T) (s : Continuous S) (m : Minimal S) (o : IsOpen D)
    (w : Semiconj f T S) (l : IsClopen U) (e : f ⁻¹' D ⊆ U)
    (g : U ⊆ f ⁻¹' closure D) (x : X) :
    found T x U ↔ Diary S (f x) D ∈ central := by
  rw [← target c l]
  apply insensitive (frontier_scarce s m o (f x))
  intro t h
  constructor
  · intro r
    have p : S^[t] (f x) ∈ closure D := by rw [← w.iterate_right]; exact g r.2
    refine ⟨r.1,?_⟩
    by_contra b
    exact h ⟨r.1,by rw [o.frontier_eq];exact ⟨p,b⟩⟩
  · rintro ⟨p,b⟩
    rw [← w.iterate_right] at b
    exact ⟨p,e b⟩

theorem entry_open_closure (s : Continuous S) (m : Minimal S)
    (o : IsOpen D) (v : IsOpen (closure D)) (y : Y) (n : ℕ) :
    entryCost S y D n ↔ finiteTest S y (closure D) n :=
  ⟨entry_lower,outside_costs s m o (continuous_id (X:=Y)) (fun _ => rfl) v Subset.rfl⟩
end
end Lens

#print axioms Lens.inside_costs
#print axioms Lens.outside_costs
#print axioms Lens.resolution_price
#print axioms Lens.resolution_answer
#print axioms Lens.entry_open_closure
