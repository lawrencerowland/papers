import Detours.DipCorridor

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {w : ℝ → ℝ} {d δ a b y s t : ℝ} {n : ℕ} {T : Trip yard P Q d}

theorem gap_size (hn : 32 ≤ n) (ha : (n:ℝ) ≤ (4*a)⁻¹)
    (hy : (4*y)⁻¹ ≤ n+1) (hd : δ ≤ exp (-16*n)) :
    400 + 800*exp (-6-(4*a)⁻¹) + δ < 400 + 100*exp (-(4*y)⁻¹) := by
  have hp : 32 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 := hd.trans (exp_le_exp.mpr (by linarith : -16*(n:ℝ) ≤ -(4*y)⁻¹))
  have he : 10 ≤ exp 5 := by
    rw [show (5:ℝ) = 5/2+5/2 by norm_num,exp_add]
    nlinarith [add_one_le_exp (5/2:ℝ)]
  have h2 : exp (-6-(4*a)⁻¹) * exp 5 ≤ exp (-(4*y)⁻¹) := by
    rw [← exp_add,exp_le_exp];linarith
  linarith [mul_le_mul_of_nonneg_left he (exp_pos (-6-(4*a)⁻¹)).le,exp_pos (-(4*y)⁻¹)]

theorem between_extremes (hw : Works w) (hb : 0 < b) (hba : b ≤ a)
    (he : centre w b = - centre w a) :
    ∃ y ∈ Icc b a, centre w y = 0 := by
  have hc : ContinuousOn (centre w) (Icc b a) :=
    fun z hz => (hw.cont z (hb.trans_le hz.1)).continuousWithinAt
  have hv : (0:ℝ) ∈ uIcc (centre w b) (centre w a) := by
    rw [mem_uIcc,he]
    rcases le_total 0 (centre w a) with h|h
    · left;constructor <;> linarith
    right;constructor <;> linarith
  rw [← uIcc_of_le hba] at hc
  have h := intermediate_value_uIcc hc hv
  rwa [uIcc_of_le hba] at h

theorem lateral (T : Trip yard P Q d) (h : s ≤ t) :
    |(T.go s).2-(T.go t).2| ≤ t-s :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (T.speed _ _ h)

theorem forced (hw : Works w) (hT : Account (land w ∘ T.go) 0 d (400+δ))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d)
    (ha : a ∈ Ioc (0:ℝ) (1/128)) (hb : 0 < b) (hba : b ≤ a)
    (h1 : Y (T.go t) = a) (h2 : Y (T.go s) = b)
    (low : δ < 400*S (b/2)) (he : centre w b = - centre w a)
    (hamp : |centre w a| = amplitude)
    (hn : 32 ≤ n) (ha' : (n:ℝ) ≤ (4*a)⁻¹)
    (hb' : (4*b)⁻¹ ≤ n+1) (hd : δ ≤ exp (-16*n)) :
    1/2048 ≤ t-s := by
  by_contra! hshort
  have hcost (y : ℝ) (hy : b ≤ y) : δ < 400*S (y/2) :=
    low.trans_le (mul_le_mul_of_nonneg_left
      (smoothTransition.monotone (by linarith)) (by norm_num))
  obtain ⟨hat,htx,hta⟩ := local_gate (covered_walk hw hT ⟨hs.trans hst,ht⟩)
    ha (hcost _ hba) h1
  have hsb := (local_gate (covered_walk hw hT ⟨hs,hst.trans ht⟩)
    ⟨hb,hba.trans ha.2⟩ low h2).2.2
  rw [he] at hsb
  have hx : |(T.go t).2| ≤ 7/4096 := by
    have hu := abs_le.mp (lateral T hst)
    have hl := abs_lt.mp hta
    have hr := abs_lt.mp hsb
    rw [abs_le]
    unfold amplitude at hamp
    rcases le_total 0 (centre w a) with h|h
    · rw [abs_of_nonneg h] at hamp
      constructor <;> linarith [hu.1,hu.2,hl.1,hl.2,hr.1,hr.2]
    rw [abs_of_nonpos h] at hamp
    constructor <;> linarith [hu.1,hu.2,hl.1,hl.2,hr.1,hr.2]
  obtain ⟨y,hy,hz⟩ := between_extremes hw hb hba he
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hst
    (Y_cont.comp T.lipschitz.continuous).continuousOn
    (show y ∈ Icc ((Y ∘ T.go) s) ((Y ∘ T.go) t) by
      simp only [Function.comp_apply,h1,h2];exact hy)
  have hy' : y ∈ Ioc (0:ℝ) (1/128) := ⟨hb.trans_le hy.1,hy.2.trans ha.2⟩
  obtain ⟨hry,hrx,_⟩ := local_gate (covered_walk hw hT ⟨hs.trans hr.1,hr.2.trans ht⟩)
    hy' (hcost _ hy.1) hr'
  have hx' : |(T.go r).2| ≤ 9/4096 := by
    linarith [abs_sub_abs_le_abs_sub (T.go r).2 (T.go t).2,lateral T hr.2,hr.1]
  have hm := middle_rise hy' hx' hz
  have hg := side_drop ha hx hamp
  have hh := after_pass hw hT (hs.trans hr.1) hr.2 ht (hy'.1.le.trans_eq hr'.symm)
  have hu (u v) (h : (T.go u).1 = v) (h' : |(T.go u).2| ≤ 3/16)
      (hv : v ∈ Ioc (0:ℝ) (1/128)) :
      land w (T.go u) = base w ((T.go u).2,v) :=
    (congrArg (land w) (show T.go u = (v,(T.go u).2) from Prod.ext h rfl)).trans
      (unrolled _ h' ⟨hv.1.le,hv.2⟩)
  rw [hu r y hry hrx hy',hu t a hat htx ha] at hh
  have hle : (4*y)⁻¹ ≤ n+1 := by
    apply le_trans _ hb'
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [hy.1]
  linarith [gap_size hn ha' hle hd]

end Descent
end Detours
