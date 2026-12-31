import SecondComplete
/-! One start, one positive diary per first setting and the same two-point closure price. Compact entry is arbitrary, even with no finite success at any setting. -/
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
variable {C : Set (P × Hue × Hue)} {l b : Hue} {V : Hue → Hue → Set X}
variable {K L : Set Tape}


theorem only_compact {F : Set (Hue × Hue)} (e : AnalyticSet F) :
    secondLaw priceTwo univ (singleCharges (fun _ => ∅))
      ((Prod.snd : Baire × Hue × Hue → Hue × Hue) ⁻¹' F) := by
  have b := single_law (F:=fun _ => ∅) isClosed_univ.analyticSet
    (fun _ => isClosed_empty.analyticSet) (fun _ _ _ => Subset.rfl) (fun _ => empty_subset _)
  rw [preimage_univ] at b
  refine ⟨b,e.preimage continuous_snd,?_,fun _ _ _ _ => mem_univ _⟩
  rintro q z w (i|h)
  · exact False.elim i
  obtain ⟨n,a⟩ := mem_iUnion.mp h
  cases n <;> exact False.elim a

theorem second_start {V : Hue → Hue → Set Tape} (h : allSecond V)
    {F : Set (Hue × Hue)} (e : AnalyticSet F) :
    ∃ x ∈ board, (∀ w, twoForAll (fun z => V z w) x) ∧
      (∀ z w, Diary nextBit x (V z w) ∈ central) ∧
      (∀ z w n, ¬ entryCost nextBit x (V z w) n) ∧
      ∀ z w, compactEntry nextBit x (V z w) ↔ (z,w) ∈ F := by
  obtain ⟨u,_,_,l,f,b⟩ := (h (continuous_id (X:=Baire)) injective_id _ _ _ _).mp (only_compact e)
  let q : Baire := fun _ => 0
  refine ⟨_,l q,fun w z => ⟨fun g => (((f w).1 z).inside q).mp g,
    (((f w).1 z).edgeCost q 1).mpr (mem_univ _),
    fun g => (((f w).1 z).edgeCost q 0).mp g⟩,
    fun z w => (((f w).1 z).dates q).mpr (mem_univ _),?_,fun z w => b q z w⟩
  intro z w n a
  have p := ((f w).2 n q z).mp a
  cases n <;> exact False.elim p

theorem one_record {O : Hue → Set Tape} {V : Hue → Hue → Set Tape}
    (v : secondEvidence O V) (h : allSecond V) (z : Hue) (b : AnalyticSet D) :
    ∃ x ∈ board, twoForAll (V z) x ∧
      (∀ w, Diary nextBit x (V z w) = Diary nextBit x (O z)) ∧
      Diary nextBit x (O z) ∈ central ∧
      (∀ w n, ¬ entryCost nextBit x (V z w) n) ∧
      ∀ w, compactEntry nextBit x (V z w) ↔ w ∈ D := by
  obtain ⟨x,a,p,q,d,e⟩ := second_start h (b.preimage continuous_snd)
  have y := v.2.2.2.2.1 _ a z
  exact ⟨x,a,fun w => p w z,y,by rw [← y 0];exact q _ _,d _,e _⟩

theorem second_complete {O : Hue → Set Tape} {V : Hue → Hue → Set Tape}
    (v : secondEvidence O V) (h : allSecond V) (z : Hue) :
    ∃ x ∈ board, twoForAll (V z) x ∧
      (∀ w, Diary nextBit x (V z w) = Diary nextBit x (O z)) ∧
      Diary nextBit x (O z) ∈ central ∧
      (∀ w n, ¬ entryCost nextBit x (V z w) n) ∧
      AnalyticComplete {t : Word | compactEntry nextBit x (V z (paintWord t))} := by
  obtain ⟨x,a,p,q,d,e,l⟩ := one_record v h z (upper.image_of_continuous paint_cont)
  refine ⟨x,a,p,q,d,e,?_⟩
  have m : {t : Word | compactEntry nextBit x (V z (paintWord t))} = DC := by
    ext t
    exact (l _).trans ⟨fun ⟨g,i,b⟩ => paint_inj b ▸ i,fun i => mem_image_of_mem _ i⟩
  rw [m]
  exact central_complete
end
end Lens

#print axioms Lens.only_compact
#print axioms Lens.second_start
#print axioms Lens.one_record
#print axioms Lens.second_complete
