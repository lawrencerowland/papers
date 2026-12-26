import Water.Balance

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


open SixCases

/-- Either an extra descent allowance or a reduction in the swing
suffices. The constants are independent of both. -/
theorem upper :
    ∃ H ≥ (4:ℝ), ∃ C > (0:ℝ), ∀ N ≥ H, ∀ u ∈ Icc (98:ℝ) 99, ∀ d ≥ (0:ℝ),
      (H/N)^2 ≤ 1-gain u ∨ ticket N ≤ d →
        limited (landscape u) 400 (400+d) (C*N) := by
  obtain ⟨K,_,hk⟩ := short_tail
  obtain ⟨H,h,hk'⟩ := (large.and (eventually_ge_atTop K)).exists
  obtain ⟨A,ha,ha'⟩ := exact_leg h
  obtain ⟨B,hb,hb'⟩ := assemble h 12
  refine ⟨H,h.1,max A B,by positivity,fun N hn u hu d hd h' => ?_⟩
  have hp : 0 ≤ N := by linarith [h.1]
  rcases h' with hm|he
  · exact relax (ha' N hn u hu hm) le_rfl (le_add_of_nonneg_right hd)
      (mul_le_mul_of_nonneg_right (le_max_left ..) hp)
  obtain ⟨V,hv,hz⟩ := meet_zero (h.1.trans hn)
  obtain ⟨b,hb,ht⟩ := hk u hu.1 N (h.1.trans hn) (hk'.trans hn) V hv.1 hz
  exact relax (hb' N hn u hu V hv hz b ht) le_rfl
    (add_le_add le_rfl (hb.trans he)) (mul_le_mul_of_nonneg_right (le_max_right ..) hp)

theorem choices :
    ∃ H ≥ (4:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N ≥ H, ∀ u ∈ Icc (98:ℝ) 99, ∀ d ≥ (0:ℝ),
      (1-gain u ≤ N⁻¹^2/16384 → d ≤ exp (-100*N^6) →
        ∀ R, limited (landscape u) 400 (400+d) R → c*N ≤ R) ∧
      ((H/N)^2 ≤ 1-gain u ∨ exp (-(N^6/8)) ≤ d →
        limited (landscape u) 400 (400+d) (C*N)) := by
  obtain ⟨c,hc,hl⟩ := lower
  obtain ⟨H,hH,C,hC,hu⟩ := upper
  exact ⟨H,hH,c,hc,C,hC,fun N hn u h d hd =>
    ⟨fun hm he R => hl N (hH.trans hn) u h d R hm he,hu N hn u h d hd⟩⟩

end Water.Fare
