import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Pi.Bounds
import Water.FiveRead

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
namespace Survey
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! Among three exceptional sets, some two together occupy less
than 94 percent of the interval. No independence is assumed. -/

theorem zone_finite {A : Set ℝ} (h : A ⊆ zone) : volume A ≠ ⊤ :=
  ((measure_mono h).trans_lt isCompact_Icc.measure_lt_top).ne

theorem pair_size {A B C : Set ℝ} (ha : scarce A 0.06002)
    (hb : scarce B 0.06002) (hc : scarce C 0.06002) :
    scarce (A ∪ B) 0.094 ∨ scarce (A ∪ C) 0.094 ∨ scarce (B ∪ C) 0.094 := by
  have h₀ := measureReal_union_add_inter (μ:=volume) (s:=A ∪ C) (t:=B ∪ C)
    (hb.2.1.union hc.2.1) (zone_finite (union_subset ha.1 hc.1))
    (zone_finite (union_subset hb.1 hc.1))
  have h₁ := measureReal_union_add_inter (μ:=volume) hb.2.1
    (zone_finite ha.1) (zone_finite hb.1)
  rw [← inter_union_distrib_right] at h₀
  have h₂ := measureReal_mono (μ:=volume)
    (union_subset (union_subset ha.1 hc.1) (union_subset hb.1 hc.1)) (zone_finite Subset.rfl)
  rw [zone,volume_real_Icc,max_eq_left (by norm_num)] at h₂
  rcases le_or_gt (volume.real (A ∪ B)) 0.094 with h|h
  · exact Or.inl ⟨union_subset ha.1 hb.1,ha.2.1.union hb.2.1,h⟩
  rcases le_or_gt (volume.real (A ∪ C)) 0.094 with g|g
  · exact Or.inr (Or.inl ⟨union_subset ha.1 hc.1,ha.2.1.union hc.2.1,g⟩)
  refine Or.inr (Or.inr ⟨union_subset hb.1 hc.1,hb.2.1.union hc.2.1,?_⟩)
  linarith [measureReal_union_le (μ:=volume) (A ∩ B) C,ha.2.2,hb.2.2,hc.2.2]

theorem sign_of_change (hk : 1000000 ≤ k) :
    centreMark k ∈ frame ∧ ∃ D, scarce D 0.00202 ∧
      ∀ u ∈ zone, u ∉ D → landscape u (centreMark k) ≠ reference (centreMark k) := by
  have h := cleared hk ⟨pi_pos,show π ≤ 8 by linarith [pi_lt_d2]⟩ (0-0.01*π)
    (show 2*(0.01:ℝ) ∈ Icc 0 1 by norm_num)
  refine ⟨(actual_change hk).1,_,by convert h using 1;norm_num,fun u hu hh he => ?_⟩
  have ht := either_arc (b:=0) (a:=0.01) (by linarith : 0 < k) hu (by norm_num) hh
  rw [sub_zero] at ht
  have hs : sin (k*u) ≠ 0 := abs_pos.mp (by linarith [last_angle])
  have hx : 128 ≤ k := by linarith
  have hz : unitShift k 99 = 0 := by
    rw [fast_site hx le_rfl,Thread.gain,smoothTransition.zero_of_nonpos (by norm_num :
      (99:ℝ)-99 ≤ 0)]
    ring
  have hw : unitShift k u ≠ 0 := by
    rw [fast_site hx (zone_dial hu).1]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by linarith [deep hu])) hs
  rcases read_zero (u:=99) (v:=u) hx (by rw [hz];norm_num) he.symm with H|H <;>
    exact hw (by linarith)

end Survey
end Water.Track
