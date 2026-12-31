import AllDialCosts
import FixedStart
/-! The diary may win everywhere, while the minimum number of marks for simultaneous entry carries a complete analytic question. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P} {B : ℕ → Set (P × Hue)}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}
variable {X : Type} [TopologicalSpace X] {T : X → X} {f : P → X} {O : Hue → Set X}
variable {w : P → Tape}


def singleCharges (F : ℕ → Shade) : ℕ → Set (Baire × Hue)
  | 0 => ∅
  | k+1 => Prod.snd ⁻¹' F k

theorem single_law {F : ℕ → Shade} (d : AnalyticSet D)
    (a : ∀ n, AnalyticSet (F n)) (i : Monotone F) (j : ∀ n, F n ⊆ D) :
    dialCostLaw priceTwo ((Prod.snd : Baire × Hue → Hue) ⁻¹' D) (singleCharges F) := by
  refine ⟨arbitrary_date_column D d,?_,?_,fun _ _ _ e => False.elim e,?_,?_,
    fun _ _ e => False.elim e⟩
  · rintro (_|n)
    · exact isClosed_empty.analyticSet
    · exact (a n).preimage continuous_snd
  · rintro (_|n) k b
    · exact empty_subset _
    · cases k with
      | zero => omega
      | succ k => exact preimage_mono (i (Nat.le_of_succ_le_succ b))
  · rintro (_|n) q z b
    · exact False.elim b
    · exact mem_univ _
  · rintro (_|n)
    · exact empty_subset _
    · exact preimage_mono (j _)

theorem single_prices {O : Hue → Set Tape} (h : allPricesAtDial O) {F : ℕ → Shade}
    (d : AnalyticSet D) (a : ∀ n, AnalyticSet (F n)) (i : Monotone F) (j : ∀ n, F n ⊆ D) :
    ∃ x ∈ board, twoForAll O x ∧ (∀ z, Diary nextBit x (O z) ∈ central ↔ z ∈ D) ∧
      ∀ n z, entryCost nextBit x (O z) (n+1) ↔ z ∈ F n := by
  obtain ⟨u,_,_,s,w,v⟩ := (h (continuous_id (X:=Baire)) injective_id _ _ _).mp
    (single_law d a i j)
  let q : Baire := fun _ => 0
  exact ⟨_,s q,fun z => ⟨fun g => ((w z).inside q).mp g,
    ((w z).edgeCost q 1).mpr (mem_univ _),fun g => ((w z).edgeCost q 0).mp g⟩,
    fun z => (w z).dates q,fun n z => v _ q z⟩

theorem entry_complete {O : Hue → Set Tape} (h : allPricesAtDial O) :
    ∃ x ∈ board, twoForAll O x ∧ (∀ z, Diary nextBit x (O z) ∈ central) ∧
      AnalyticComplete {z : Word | entryCost nextBit x (O (paintWord z)) 1} ∧
      ∀ n z, entryCost nextBit x (O z) (n+1) ↔ entryCost nextBit x (O z) 1 := by
  obtain ⟨x,s,t,b,v⟩ := single_prices h (F:=fun _ => paintWord '' DC)
    isClosed_univ.analyticSet (fun _ => upper.image_of_continuous paint_cont)
    (fun _ _ _ => Subset.rfl) (fun _ => subset_univ _)
  refine ⟨x,s,t,fun z => (b z).mpr (mem_univ _),?_,fun n z => (v n z).trans (v 0 z).symm⟩
  have e : {z : Word | entryCost nextBit x (O (paintWord z)) 1} = DC := by
    ext z
    exact (v 0 _).trans ⟨fun ⟨q,t,e⟩ => paint_inj e ▸ t,fun t => mem_image_of_mem _ t⟩
  rw [e]
  exact central_complete
end
end Lens

#print axioms Lens.single_law
#print axioms Lens.single_prices
#print axioms Lens.entry_complete
