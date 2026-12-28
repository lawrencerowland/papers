import Grooves.FanBound
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

/-- Rate bound for the total depth, before the small strict radial fall. -/
def lossRate (m e K d : ℝ) :=
  m*(2*(1+e)^2*(1+e)*(1+d*K)+d*K)

structure Grid (s : Spec) where
  A : Fan
  K : ℝ
  kn : 0 ≤ K
  control : ∀ j < A.J, A.Controls s.a K j
  n : ℕ
  np : 0 < n
  cycle : n % A.J = 0
  d : ℝ
  dp : 0 < d
  span : s.a+d*((n:ℝ)+((n/A.J:ℕ):ℝ)) = s.R
  m : ℝ
  mp : 0 < m
  small : 2*(d*m) ≤ min s.δ 1
  enough : s.L*s.R-s.η/2 ≤ 2*n*(d*m)
  margin : lossRate m A.e K d < s.L

namespace Spec
variable (s : Spec)

theorem aR : s.a < s.R := by
  apply lt_of_mul_lt_mul_left _ s.lp.le
  rw [s.aw,s.length_R]
  linarith [s.room,s.hp]

theorem choose_speed :
    ∃ m : ℝ, 0 < m ∧ 2*m < s.L ∧ s.L*s.R-s.η/4 < 2*m*(s.R-s.a) := by
  refine ⟨(s.L-s.η/16)/2,by linarith [s.large,s.small],by linarith [s.hp],?_⟩
  nlinarith [s.aw,s.hp,s.Rs,s.ap]

theorem choose_fan {m : ℝ} (hm : 2*m < s.L)
    (hd : s.L*s.R-s.η/4 < 2*m*(s.R-s.a)) :
    ∃ A : Fan, (s.L*s.R-s.η/2) * ((A.J:ℝ)+1) < 2*m*(s.R-s.a)*A.J ∧
      lossRate m A.e 0 0 < s.L := by
  have hc : Continuous (fun e : ℝ => lossRate m e 0 0) := by unfold lossRate;fun_prop
  have h0 : lossRate m 0 0 0 < s.L := by unfold lossRate;linarith
  obtain ⟨e,he,he',h⟩ := pick_above zero_lt_one (hc.continuousAt.eventually (gt_mem_nhds h0))
  obtain ⟨j,hj⟩ := exists_nat_gt ((s.L*s.R-s.η/2)/(s.η/4))
  have hu := (div_lt_iff₀ (by linarith [s.hp] : 0 < s.η/4)).mp hj
  have hp : 0 < j := by
    by_contra! ha
    rw [show j = 0 by omega,Nat.cast_zero] at hu
    linarith [s.length_R,s.room,s.hp]
  refine ⟨⟨j,hp,e,he,he'.le⟩,?_,h⟩
  change (s.L*s.R-s.η/2) * ((j:ℝ)+1) < 2*m*(s.R-s.a)*j
  linarith only [hu,mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg (α:=ℝ) j)]

theorem choose_step {m : ℝ} (A : Fan) (K : ℝ) (hc : lossRate m A.e 0 0 < s.L) :
    ∃ k : ℕ, 0 < k ∧ ∃ d : ℝ, 0 < d ∧ d*(k*((A.J:ℝ)+1)) = s.R-s.a ∧
      2*(d*m) ≤ min s.δ 1 ∧ lossRate m A.e K d < s.L := by
  have h : ∀ᶠ x in 𝓝 (0:ℝ), 2*(x*m) < min s.δ 1 ∧ lossRate m A.e K x < s.L := by
    have h₁ : Continuous (fun x : ℝ => 2*(x*m)) := by fun_prop
    have h₂ : Continuous (fun x : ℝ => lossRate m A.e K x) := by unfold lossRate;fun_prop
    exact (h₁.continuousAt.eventually (gt_mem_nhds
      (show 2*(0*m) < min s.δ 1 by simpa using lt_min s.accuracy zero_lt_one))).and
      (h₂.continuousAt.eventually (gt_mem_nhds
        (show lossRate m A.e K 0 < s.L by simpa [lossRate] using hc)))
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨k,hk⟩ := exists_nat_gt ((s.R-s.a)/b)
  have hh := sub_pos.mpr s.aR
  have hp := (div_pos hh hb).trans hk
  have hv := (div_lt_iff₀ hb).mp hk
  let w := (k:ℝ)*(A.J+1:ℝ)
  have hw : 0 < w := by unfold w;positivity
  have h0 := div_pos hh hw
  have hlt : (s.R-s.a)/w < b := by
    rw [div_lt_iff₀ hw]
    have hw' : (k:ℝ) ≤ w := le_mul_of_one_le_right hp.le (by simp)
    nlinarith
  obtain ⟨h₁,h₂⟩ := hb' (y:=(s.R-s.a)/w) (by rw [Real.dist_eq,sub_zero,abs_of_pos h0];exact hlt)
  exact ⟨k,by exact_mod_cast hp,_,h0,div_mul_cancel₀ _ hw.ne',h₁.le,h₂⟩

end Spec

end Sharp
end Grooves
