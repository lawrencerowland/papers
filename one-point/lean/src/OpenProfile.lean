import MenuCosts
/-! The five families of questions at an open target, including every positive finite budget. Index zero denotes one point. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {X : Type} [TopologicalSpace X] {T : X → X} {V : Set X} {v : P → X}

structure Profile (P : Type) where
  inside : Set P
  dates : Set P
  closed : Set P
  cost : ℕ → Set P
  edgeCost : ℕ → Set P

structure coherent (a : Profile P) : Prop where
  insideAnalytic : AnalyticSet a.inside
  datesAnalytic : AnalyticSet a.dates
  closedAnalytic : AnalyticSet a.closed
  costAnalytic : ∀ n, AnalyticSet (a.cost n)
  edgeAnalytic : ∀ n, AnalyticSet (a.edgeCost n)
  costUp : Monotone a.cost
  edgeUp : Monotone a.edgeCost
  insideDates : a.inside ⊆ a.dates
  datesClosed : a.dates ⊆ a.closed
  costInside : ∀ n, a.cost n ⊆ a.inside
  costEdge : ∀ n, a.cost n ⊆ a.edgeCost n
  edgeClosed : ∀ n, a.edgeCost n ⊆ a.closed
  edgeOne : a.edgeCost 0 ⊆ a.dates

structure showsProfile (T : X → X) (V : Set X) (v : P → X) (a : Profile P) : Prop where
  inside : ∀ q, Chorus.found T (v q) V ↔ q ∈ a.inside
  dates : ∀ q, Diary T (v q) V ∈ central ↔ q ∈ a.dates
  closed : ∀ q, Chorus.found T (v q) (closure V) ↔ q ∈ a.closed
  cost : ∀ q n, finiteTest T (v q) V n ↔ q ∈ a.cost n
  edgeCost : ∀ q n, finiteTest T (v q) (closure V) n ↔ q ∈ a.edgeCost n

def shortList (H : Album) (n : ℕ) : Album := cyclical (fun i : Fin (n+1) => H i.val)

theorem short_range (H : Album) (n : ℕ) :
    range (shortList H n) = range (fun i : Fin (n+1) => H i.val) := (cycle_all n).range_comp (fun i : Fin (n+1) => H i.val)

theorem short_in (H : Album) (n : ℕ) : range (shortList H n) ⊆ range H := by
  rw [short_range]
  exact range_subset_iff.mpr fun i => mem_range_self i.val

theorem on_short (H : Album) (l : i ≤ n) : H i ∈ range (shortList H n) := by
  rw [short_range]
  exact ⟨⟨i,Nat.lt_succ_of_le l⟩,rfl⟩

theorem short_cost (H : Album) (n : ℕ) : affordable n (shortList H n) :=
  ⟨_,(short_range H n).subset⟩

theorem price_lower (h : Injective H) (a : affordable n (shortList H m)) : m ≤ n := by
  obtain ⟨y,g⟩ := a
  rw [short_range] at g
  choose f b using fun i : Fin (m+1) => g (mem_range_self i)
  have c : Injective f := fun i j u => Fin.ext
    (h ((b i).symm.trans ((congrArg y u).trans (b j))))
  have q := Fintype.card_le_of_injective f c
  simp only [Fintype.card_fin] at q
  omega

theorem never_affordable (h : Injective H) (n : ℕ) : ¬affordable n H := by
  rintro ⟨y,g⟩
  exact Nat.not_succ_le_self _ (price_lower h ⟨y,(short_in _ (n+1)).trans g⟩)

end
end Lens

#print axioms Lens.short_range
#print axioms Lens.short_in
#print axioms Lens.on_short
#print axioms Lens.short_cost
#print axioms Lens.price_lower
#print axioms Lens.never_affordable
