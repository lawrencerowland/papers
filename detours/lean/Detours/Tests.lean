import Detours.Classify
import Detours.Middle
import Detours.Wet

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


namespace Tests
open Eye Waves Waves.Route

/-- Clockwise via a corner and straight across agree for this ruler. -/
theorem compare :
    span P Q = 4 ∧ span P (-1,1) + span (-1,1) Q = 4 ∧
    2 * Real.sqrt 2 < 4 := by
  norm_num [span,P,Q]
  nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]

def pair : Scene Bool where
  z i := if i then 300 else 200
  r i := if i then 2000 else 1000
  height := continuous_of_discreteTopology
  distance := continuous_of_discreteTopology
  positive := by intro i;cases i <;> norm_num

theorem changed :
    source pair 90 false ∧ ¬ source pair 90 true ∧
    source pair 100 false ∧ source pair 100 true ∧
    ¬ source pair 110 false ∧ source pair 110 true ∧
    virtualRange pair 100 10 = 4000/3 := by
  have lo : source pair 90 false := by intro k;cases k <;> norm_num [Eye.ray,pair]
  have hi : source pair 110 true := by intro k;cases k <;> norm_num [Eye.ray,pair]
  refine ⟨lo,fun h => ?_,?_,?_,fun h => ?_,hi,?_⟩
  · have := h false
    norm_num [Eye.ray,pair] at this
  · intro k;cases k <;> norm_num [Eye.ray,pair]
  · intro k;cases k <;> norm_num [Eye.ray,pair]
  · have := h true
    norm_num [Eye.ray,pair] at this
  rw [virtualRange,show (100:ℝ)-10 = 90 by norm_num,show (100:ℝ)+10 = 110 by norm_num,
    Eye.wins lo,Eye.wins hi]
  norm_num [Eye.ray,pair]

theorem bounded :
    ∃ g : Plane → ℝ, Admissible g ∧ Last.same g (Last.hill 0) ∧
      bestPass g = 400 ∧ crosses g 400 271 := by
  have hs : slowCount (fun _ => 1) := by
    intro c hc
    exact Eventually.of_forall (fun n => by simp only [Nat.cast_one];exact Real.one_le_exp (by positivity))
  obtain ⟨g,hg,hp,hr,_,ht⟩ := design _ monotone_const hs
  refine ⟨g,hg,hr,hp,?_⟩
  rw [← hp,budget_test hg]
  intro n hn
  exact (ht n hn).2.trans (by norm_num)

theorem congested :
    ∃ f g : Plane → ℝ, Last.same f g ∧ Last.alternatives f 1 ∧ Last.alternatives g 1 ∧
      (∀ y, f (0,y) = g (0,y)) ∧ Waves.wins f g ∧ Waves.wins g f := by
  obtain ⟨f,g,hf,hg,_,_,hs,hx,_,_,_,_,_,hl,hr⟩ :=
    leapfrog _ feasible_rate 1 zero_lt_one {0} (finite_singleton _)
  exact ⟨f,g,hs,hf,hg,hx 0 rfl,hl,hr⟩

end Tests
end Detours
