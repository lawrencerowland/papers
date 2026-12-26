import Water.Turns

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Fare
open Paired Paired.Sard

open Last RootRidge FixedFloor
open scoped NNReal

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open Wrap SixCases
variable {N R : ℝ}

theorem transfer (W : Warp) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : Plane → ℝ) (a d R : ℝ),
      limited (f ∘ W.map) a d R → limited f a d (C*R) := by
  obtain ⟨K,hK⟩ := Thread.compact_lip W.smooth frame_compact frame_convex
  refine ⟨max 1 (K:ℝ),le_max_left ..,?_⟩
  rintro f a d R ⟨hR,X,Y,hw,hi,hv,hb⟩
  refine ⟨mul_nonneg (by positivity) hR,_,_,W.walk hw,hi,?_,hb⟩
  have ht := hK.comp_eVariationOn_le
    (show MapsTo (fun t => (X t,Y t)) times frame from fun _ => walk_in hw)
  have hh := ht.trans (mul_le_mul_of_nonneg_left hv (show (0:ℝ≥0∞) ≤ (K:ℝ≥0∞) from bot_le))
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul K.coe_nonneg] at hh
  exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) hR))

def flatten := wrap.thenMap across

theorem down_map :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u ∈ Icc (98:ℝ) 99, ∀ d R,
      limited (landscape u) 400 (400+d) R → limited (bank u) 400 (400+d) (C*R) := by
  obtain ⟨C,hC,ht⟩ := transfer flatten
  refine ⟨C,hC,fun u hu d R h => ?_⟩
  rw [left hu.2] at h
  exact ht (bank u) _ _ _ h

theorem up_map :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u ∈ Icc (98:ℝ) 99, ∀ d R,
      limited (bank u) 400 (400+d) R → limited (landscape u) 400 (400+d) (C*R) := by
  obtain ⟨C,hC,ht⟩ := transfer flatten.flip
  refine ⟨C,hC,fun u hu d R h => ?_⟩
  rw [left hu.2]
  apply ht
  change limited ((bank u ∘ flatten.map) ∘ flatten.map.symm) _ _ _
  simpa only [Function.comp_assoc,Homeomorph.self_comp_symm,Function.comp_id] using h

/-- Both parameters can vary. For costs at most exp(-100 N⁶) above
the compulsory 400 m and relative loss of amplitude at most
1/(16384 N²), every admissible walk is at least a constant times N. -/
theorem lower :
    ∃ c > (0:ℝ), ∀ N ≥ (4:ℝ), ∀ u ∈ Icc (98:ℝ) 99, ∀ d R,
      1-gain u ≤ toll N → d ≤ fine N → limited (landscape u) 400 (400+d) R → c*N ≤ R := by
  obtain ⟨C,hC,ht⟩ := down_map
  have hp : 0 < C := by linarith
  refine ⟨(1/32768)/C,by positivity,fun N h u hu d R hc hd hl => ?_⟩
  have hk := raw_lower h hu.1 hc hd (ht u hu d R hl)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith

end Water.Fare
