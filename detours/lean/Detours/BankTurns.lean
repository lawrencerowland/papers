import Detours.BankWalk

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Descent (Y amplitude gap_size between_extremes works_sway)
variable {N : Plan} {k n : ℕ} {δ d τ s t a b : ℝ}

theorem step_time (ha : Slow (frequency N)) (T : Journey N k δ d τ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d)
    (hu : close k a) (hb : 0 < b) (hba : b ≤ a)
    (h1 : Y (T.go t) = a) (h2 : Y (T.go s) = b)
    (low : δ < 400*S (b/2)) (he : swing N b = -swing N a)
    (hamp : |swing N a| = amplitude)
    (hn : 32 ≤ n) (ha' : (n:ℝ) ≤ (4*a)⁻¹)
    (hb' : (4*b)⁻¹ ≤ n+1) (hd : δ ≤ exp (-16*n)) :
    τ ≤ t-s := by
  by_contra! hshort
  have hcost (y : ℝ) (hy : b ≤ y) : δ < 400*S (y/2) :=
    low.trans_le (mul_le_mul_of_nonneg_left
      (smoothTransition.monotone (by linarith)) (by norm_num))
  have at_point (r y : ℝ) (hr : r ∈ Icc s t) (hy : y ∈ Icc b a) (hz : Y (T.go r) = y) :
      mapHill N (slide k) (T.go r) = plain N (slide k) ((T.go r).2,y) ∧
      |(T.go r).2-swing N y| < 1/16 := by
    have hq := covered ha T (show r ∈ Icc (0:ℝ) d from ⟨hs.trans hr.1,hr.2.trans ht⟩)
    have hw := through (by rw [hz];exact hu.lower (hb.trans_le hy.1) hy.2 : close k (Y (T.go r)))
      (by rw [hz];exact hcost _ hy.1) hq
    rwa [hz] at hw
  obtain ⟨hat,hta⟩ := at_point t a (right_mem_Icc.mpr hst) (right_mem_Icc.mpr hba) h1
  have hsb := (at_point s b (left_mem_Icc.mpr hst) (left_mem_Icc.mpr hba) h2).2
  rw [he] at hsb
  have hx : |(T.go t).2| ≤ 7/4096 := by
    have hv := abs_le.mp (T.pace s t hs hst ht hshort)
    have hl := abs_lt.mp hta
    have hr := abs_lt.mp hsb
    rw [abs_le]
    unfold amplitude at hamp
    rcases le_total 0 (swing N a) with h|h
    · rw [abs_of_nonneg h] at hamp
      constructor <;> linarith [hv.1,hv.2,hl.1,hl.2,hr.1,hr.2]
    rw [abs_of_nonpos h] at hamp
    constructor <;> linarith [hv.1,hv.2,hl.1,hl.2,hr.1,hr.2]
  have hd' := he
  rw [same_swing _ hu.1.2,same_swing _ (hba.trans hu.1.2)] at hd'
  obtain ⟨y,hy,hz⟩ := between_extremes (works_sway ha) hb hba hd'
  rw [← same_swing N (hy.2.trans hu.1.2)] at hz
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hst
    ((visit T).mono (Icc_subset_Icc hs ht))
    (show y ∈ Icc ((Y ∘ T.go) s) ((Y ∘ T.go) t) by
      simp only [Function.comp_apply,h1,h2];exact hy)
  have hv := hu.lower (hb.trans_le hy.1) hy.2
  obtain ⟨hry,_⟩ := at_point r y hr hy hr'
  have hx' : |(T.go r).2| ≤ 9/4096 := by
    linarith [abs_sub_abs_le_abs_sub (T.go r).2 (T.go t).2,
      T.pace r t (hs.trans hr.1) hr.2 ht (by linarith [hr.1])]
  have hm := peak hv hx' hz
  have hl := trough hu hx hamp
  have hh := after_bar ha T (hs.trans hr.1) hr.2 ht (hv.1.1.le.trans_eq hr'.symm)
  rw [hry,hat] at hh
  have hle : (4*y)⁻¹ ≤ n+1 := by
    apply le_trans _ hb'
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [hy.1]
  linarith [gap_size hn ha' hle hd]

end Bank
end Detours
