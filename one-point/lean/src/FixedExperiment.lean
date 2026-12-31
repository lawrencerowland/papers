import RoomOnDial
import OneMatch
/-! One start and one regular question fixed before choosing the survey, any exceptional set or even the analytic relation to be tested. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable [Layout] {x y : Tape} {t n i j : ℕ} {b l : Word} {z w : Hue} {r : ℕ → ℕ}

def singleExperiment (x : Tape) (r : ℕ → ℕ) (z : Hue) :=
  x ∈ board ∧ Diary nextBit x (dialTarget r z) ∈ central ∧
    compactEntry nextBit x (dialTarget r z) ∧
    (∀ b, twoForAll (secondTarget b r z) x) ∧
    (∀ b w n, ¬entryCost nextBit x (secondTarget b r z w) n) ∧
    (∀ b w, compactEntry nextBit x (secondTarget b r z w) ↔ w ∈ masterQuestion)

theorem fixed_experiment (d : largeSteps r) (z : Hue) :
    ∃ x, singleExperiment x r z := by
  let F : Set (Hue × Hue) := Prod.snd ⁻¹' masterQuestion
  have e : AnalyticSet F := master_analytic.preimage continuous_snd
  obtain ⟨u,_,_,l,f⟩ := before_survey d (continuous_id (X:=Baire)) injective_id (only_compact e)
  let q : Baire := fun _ => 0
  let k : Word := fun _ => false
  have t : Diary nextBit (u q) (dialTarget r z) ∈ central := by
    rw [← second_diary k r z 0 (l q)]
    exact ((((f k).1 0).1 z).dates q).mpr (mem_univ _)
  refine ⟨u q,l q,t,(first_door d z _).mp t,fun b w =>
    ⟨fun g => ((((f b).1 w).1 z).inside q).mp g,
     ((((f b).1 w).1 z).edgeCost q 1).mpr (mem_univ _),
     fun g => ((((f b).1 w).1 z).edgeCost q 0).mp g⟩,?_,fun b w => (f b).2 q z w⟩
  intro b w n a
  have p := (((f b).1 w).2 n q z).mp a
  cases n <;> exact False.elim p

theorem rewire (h : singleExperiment x r z)
    {P : Type} [TopologicalSpace P] {j : P → Baire} (v : Continuous j) (s : Injective j)
    {D : Set P} (l : AnalyticSet D) :
    ∃ f : P → Hue, Continuous f ∧ Injective f ∧ ∀ b p,
      compactEntry nextBit x (secondTarget b r z (f p)) ↔ p ∈ D := by
  obtain ⟨f,a,i,k⟩ := master_dial v s l
  exact ⟨f,a,i,fun b p => (h.2.2.2.2.2 b _).trans (k p)⟩

theorem master_evidence (h : singleExperiment x r z)
    (μ : ℕ → Measure Tape) [∀ i, SFinite (μ i)] (E : Set Tape) (d : E.Countable) :
    ∃ b, (∀ i, μ i (watchList b) = 0) ∧ (∀ y ∈ E, y ∉ watchList b) ∧
      (∀ y ∉ watchList b, ∀ z w, Diary nextBit y (secondTarget b r z w) =
        Diary nextBit y (dialTarget r z)) ∧
      (∀ w, Diary nextBit x (secondTarget b r z w) = Diary nextBit x (dialTarget r z)) := by
  obtain ⟨b,k,l⟩ := unobserved μ E d
  refine ⟨b,k,l,?_,fun w => second_diary b r z w h.1⟩
  intro y a u w
  ext t
  refine ⟨fun v => ⟨v.1,v.2.1⟩,fun v => ⟨v.1,v.2,Or.inl ?_⟩⟩
  exact fun q => a (mem_iUnion.mpr ⟨t,q.2.2.2⟩)
end
end Lens

#print axioms Lens.fixed_experiment
#print axioms Lens.rewire
#print axioms Lens.master_evidence
