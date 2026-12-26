import Detours.Example

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Water.Last Water.Wrap Water.Spiral
namespace Route

variable {f : Plane → ℝ} {d : ℝ}

/-- A countable test for exact finite travel, including the same budget. -/
theorem budget_test (hf : Admissible f) :
    crosses f (bestPass f) d ↔ ∀ n ≥ 33, L f (slack n) ≤ d := by
  constructor
  · intro h n hn
    have ht := slack_pos (by omega : 0 < n)
    exact (attained hf ht).2 _ (Water.Detour.lower h (sub_le_self _ ht.le))
  intro h
  apply close_floor hf.smooth.continuous
  intro δ hd
  obtain ⟨n,hn,hu⟩ := ((eventually_ge_atTop 33).and
    ((tendsto_nhdsWithin_iff.mp levels_down).1.eventually (gt_mem_nhds hd))).exists
  have ht := longer (attained hf (slack_pos (by omega : 0 < n))).1 (h n hn)
  exact Water.Detour.lower ht (sub_le_sub_left (show slack n < δ from hu).le _)

theorem necessary {F : Plan} (hf : Admissible f)
    (h : ∀ n ≥ 33, (F n:ℝ)/8 ≤ L f (slack n)) : slowCount F := by
  intro c hc
  have hp : 0 < c/2 := by positivity
  have ht : Tendsto (fun n : ℕ => exp (c/2*n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hp)
  filter_upwards [eventually_ge_atTop 33,no_faster hf hp,
    ht.eventually (eventually_ge_atTop 8)] with n hn he hu
  rw [show c*n = c/2*n+c/2*n by ring,Real.exp_add]
  exact le_trans (by linarith [h n hn] : (F n:ℝ) ≤ 8*exp (c/2*n))
    (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)

theorem classification (F : Plan) (hm : Monotone F) :
    slowCount F ↔ ∃ g : Plane → ℝ, Admissible g ∧ bestPass g = 400 ∧
      Last.same g (Last.hill 0) ∧ (Tendsto F atTop atTop → alternatives g 1) ∧
      ∀ n ≥ 33, L g (slack n) ∈ Icc ((F n:ℝ)/8) (265+6*F n) := by
  refine ⟨design F hm,?_⟩
  rintro ⟨_,hg,_,_,_,hx⟩
  exact necessary hg (fun n hn => (hx n hn).1)

/-- All sampled orders occur on a single record. The cost of an
exact-level trip, if finite, transfers in both directions. -/
theorem copy_length (hf : Admissible f) :
    ∃ g : Plane → ℝ, Admissible g ∧ bestPass g = 400 ∧ Last.same g (Last.hill 0) ∧
      (∀ n ≥ 33, L g (slack n) ∈ Icc (L f (slack n) / 8) (74 * L f (slack n))) ∧
      (∀ D, crosses f (bestPass f) D → crosses g 400 (74*D)) ∧
      (∀ D, crosses g 400 D → crosses f (bestPass f) (8*D)) := by
  obtain ⟨g,hg,hp,hr,hs⟩ := universal hf
  refine ⟨g,hg,hp,hr,hs,?_,?_⟩
  · intro D h
    rw [← hp,budget_test hg]
    intro n hn
    exact (hs n hn).2.trans (mul_le_mul_of_nonneg_left
      ((budget_test hf).mp h n hn) (by norm_num))
  intro D h
  rw [← hp,budget_test hg] at h
  rw [budget_test hf]
  intro n hn
  linarith [(hs n hn).1,h n hn]

end Route
end Waves
end Detours
