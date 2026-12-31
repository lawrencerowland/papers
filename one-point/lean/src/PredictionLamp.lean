import Forecasts
import NoChoice
/-! A single compact family where each input has a single-point solution. At a suitable input the prescribed colour is compulsory in every carrier, including infinite ones. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {x : Script} {z : Hue} {h : Script → Word}
variable [Layout]

def fixedFamily (f : Script → Tape) :=
  Continuous f ∧ (∀ x, f x ∈ board ∧ f x ∈ strip) ∧
    (∀ x D, available nextBit torch screen (f x) D ↔ ∃ z ∈ D, (x,z) ∈ forest) ∧
    (∀ x z, mate nextBit torch screen (f x) z ↔ (x,z) ∈ forest)

def compulsory (q : Tape) (z : Hue) :=
  mate nextBit torch screen q z ∧ ∀ K ⊆ torch, Chorus.carries nextBit q K → z ∈ screen '' K

theorem forecast_family : ∃ f, fixedFamily f := by
  obtain ⟨j,v,w⟩ := script_input
  obtain ⟨f,c,e,t,d⟩ := alone v w forest_analytic
  refine ⟨f,c,e,fun x D => (t x D).trans ⟨?_,Or.inr⟩,d⟩
  rintro (rfl|b)
  · obtain ⟨y,b⟩ := forest_total x
    exact ⟨_,mem_univ _,b⟩
  · exact b

variable {f : Script → Tape}

theorem always_one (w : fixedFamily f) (x : Script) :
    ∃ y ∈ torch, Chorus.carries nextBit (f x) {y} := by
  obtain ⟨z,a⟩ := forest_total x
  obtain ⟨y,b,_,c⟩ := (w.2.2.2 x z).mpr a
  exact ⟨_,b,Chorus.singleton_back continuous_next tape_minimal c⟩

theorem controls_mates {q : Tape} (h : compulsory q z) (y : Hue) :
    mate nextBit torch screen q y ↔ y = z := by
  constructor
  · rintro ⟨a,b,rfl,k⟩
    have p := h.2 _ (singleton_subset_iff.mpr b) (Chorus.singleton_back continuous_next tape_minimal k)
    rw [image_singleton,mem_singleton_iff] at p
    exact p.symm
  · rintro rfl;exact h.1

theorem forces (w : fixedFamily f) (v : byBits h) :
    ∃ x, compulsory (f x) (paintWord (h x)) := by
  obtain ⟨x,p⟩ := pin_down v
  refine ⟨x,(w.2.2.2 x _).mpr ((p _).mpr rfl),fun K b e => ?_⟩
  obtain ⟨z,a,l⟩ := (w.2.2.1 x _).mp ⟨K,b,e,Subset.rfl⟩
  rwa [←(p z).mp l]

theorem avoids_lists (w : fixedFamily f) (g : ℕ → Script → Hue)
    (a : ∀ n, MeasurableSet {x | g n x n = 0}) :
    ∃ x z, compulsory (f x) z ∧ ∀ n, g n x ≠ z := by
  let v := fun x n => decide (g n x n = 0)
  have u : byBits v := fun n => by simp only [v,decide_eq_true_eq];exact a n
  obtain ⟨x,e⟩ := forces w u
  refine ⟨x,_,e,fun n b => ?_⟩
  have r := congrFun b n
  by_cases p : g n x n = 0 <;> simp [paintWord,printBit,v,p] at r

theorem every_prediction (w : fixedFamily f) {g : Guess} (a : legitimateGuess g) :
    ∃ x b, compulsory (f x) (paintWord b) ∧ ∀ n, g x (history b n) ≠ b n := by
  obtain ⟨x,e⟩ := forces w (foil_borel a)
  exact ⟨x,_,e,always_wrong _ _⟩

theorem zero_probability (w : fixedFamily f) {F : Forecast} (a : consistentWeights F) :
    ∃ x b, compulsory (f x) (paintWord b) ∧
      (∀ n, F x (history b n) ≤ (1/2:ℝ)^n) ∧
      ∀ r : ℝ, 0 < r → ∃ n, F x (history b n) < r := by
  obtain ⟨x,e⟩ := forces w (foil_borel (bet_borel a))
  exact ⟨x,_,e,lose_every_bet a x,fun _ => arbitrarily_small a x⟩
end
end Lens

#print axioms Lens.forecast_family
#print axioms Lens.always_one
#print axioms Lens.controls_mates
#print axioms Lens.forces
#print axioms Lens.avoids_lists
#print axioms Lens.every_prediction
#print axioms Lens.zero_probability
