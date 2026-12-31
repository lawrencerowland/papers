import PartialAnalytic
/-! Only the inspected values in a finite plan count. Uninspected entries may be filled with any permitted value. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory Metric
variable {P X Y : Type} [TopologicalSpace P] [MetricSpace X] [MetricSpace Y] {A L : Set Y}
variable {n m i : ℕ} {y : ℕ → X} {z : ℕ → Y} {c : Y → X} {T : Y → Y} {v : P → Y}
variable {S : Set (P × (ℕ → X))} {F : ℕ → Set (P × (ℕ → X))}

theorem partial_prices (a : asksTogether T v (consulted L A c) S F) (p : P) (y : ℕ → X)
    (n : ℕ) : (p,y) ∈ F n ↔ ∃ x : Fin (n+1) → X, range x ⊆ spread y ∧ (p,cyclical x) ∈ F n := by
  rw [←(a p y).2 n]
  constructor
  · rintro ⟨z,b,m⟩
    let x := fun i => if z i ∈ A then c (z i) else y 0
    refine ⟨x,range_subset_iff.mpr fun i => ?_,((a _ _).2 n).mp ⟨z,?_,m⟩⟩
    · dsimp only [x]
      split
      · next h => exact (b (mem_range_self i)).2.resolve_left (fun e => e h)
      · exact subset_closure (mem_range_self _)
    · rw [cycles]
      rintro _ ⟨i,rfl⟩
      refine ⟨(b (mem_range_self i)).1,?_⟩
      by_cases h : z i ∈ A
      · exact Or.inr ⟨i,if_pos h⟩
      · exact Or.inl h
  · rintro ⟨x,b,l⟩
    obtain ⟨z,k,m⟩ := ((a _ _).2 n).mpr l
    rw [cycles] at k
    exact ⟨z,fun _ d => ⟨(k d).1,(k d).2.imp_right (fun e => b e)⟩,m⟩

theorem bound_partial [CompactSpace Y] [PolishSpace Y] [PolishSpace X] [PolishSpace P]
    (t : Continuous T) (l : IsClopen L) (u : IsClosed A) (d : Continuous c) (b : Continuous v)
    (o : ∀ p, Chorus.found T (v p) L) (a : asksTogether T v (consulted L A c) S F) :
    jointLaw S F := by
  refine ⟨?_,?_,?_,?_,fun n => ⟨?_,?_,fun p y => partial_prices a p y n⟩⟩
  · rw [show S = {p : P × (ℕ → X) | Chorus.found T (v p.1) (consulted L A c (spread p.2))} from
      Set.ext fun _ => (a _ _).1.symm]
    exact parts_analytic t l.1 u.isCompact d b
  · intro p y h
    apply (a p y).1.mp
    rw [h,consulted,preimage_univ,union_univ,inter_univ]
    exact o p
  · intro p y z h g
    obtain ⟨K,r,w⟩ := (a p y).1.mpr g
    exact (a p z).1.mp ⟨K,fun _ u => ⟨(r u).1,(r u).2.imp_right (fun e => h e)⟩,w⟩
  · intro n m h p w
    exact ((a _ _).2 m).mp (padTuple h (((a _ _).2 n).mpr w))
  · rw [show F n = {p : P × (ℕ → X) | finiteTest T (v p.1) (consulted L A c (spread p.2)) n}
      from Set.ext fun _ => ((a _ _).2 n).symm]
    exact tuples_partial t l.2 u d b n
  · intro p g
    obtain ⟨z,r,w⟩ := ((a _ _).2 n).mpr g
    exact (a _ _).1.mp ⟨_,r,w⟩
end
end Lens

#print axioms Lens.partial_prices
#print axioms Lens.bound_partial
