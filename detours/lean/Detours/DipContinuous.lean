import Detours.DipPair
import Water.NoBill

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {N : Plan} {n : ℕ}

/-- An unattained bill even for arbitrary continuous walks. Work in the
    raw chart. No speed hypothesis or time reparametrisation. -/
theorem misses_exact (ha : Slow (frequency N)) (hm : ∀ᶠ n in atTop, 1 ≤ N n) :
    ¬ Last.feasible (hills N) 400 := by
  rw [hills,land,move_bills,move_bills]
  rintro ⟨X,Z,hw,hf⟩
  let w := sway (frequency N)
  let g := fun t => base w (X t,Z t)
  have hv : Works w := works_sway ha
  have h0 : g (-1) = 800 := by
    unfold g;rw [hw.2.2.1,hw.2.2.2.1,(admissible hv).left]
  have hp (t : ℝ) (ht : t ∈ times) : 400 ≤ g t := by
    have hh : g (-1) - g t ≤ 400 := includes_drop hf ht
    linarith
  obtain ⟨s,hs,u,hu,hsu,hz,hpos,hx⟩ := Thread.after_middle hw (by norm_num : (0:ℝ) < 1/4096)
  have hb : g s ≤ 400 := by
    apply (below (w (Z s)) (X s) (hw.2.2.2.2.2.2 _ hs).2).trans
    rw [hz,pass_row]
  obtain ⟨n,hn,hm',hl⟩ := ((eventually_ge_atTop 32).and
    (hm.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (1/Z u))))).exists
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : 1/(n:ℝ) ≤ Z u := by
    rw [div_le_iff₀ hn',mul_comm]
    exact ((div_lt_iff₀ hpos).mp hl).le
  let a := Waves.row n (N n) 0
  let b := Waves.row n (N n) 1
  have hA := (row_bounds hn hm' (Nat.zero_le _)).1
  have hB := (row_bounds hn hm' hm').1
  have ha' : a ≤ Z u := (row_bounds hn hm' (Nat.zero_le _)).2.trans hh
  have hb' : b ≤ a := ((gates hn hm' (le_refl _)).order 0 hm').le
  have h1 : centre w a = amplitude := by simpa only [pow_zero,one_mul] using extreme hn hm' (Nat.zero_le _)
  have h2 : centre w b = -amplitude := by simpa only [pow_one,neg_one_mul] using extreme hn hm' hm'
  have h3 : centre w b = -centre w a := by rw [h1,h2]
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hsu
    (hw.2.1.mono (Icc_subset_Icc hs.1 hu.2))
    (show a ∈ Icc (Z s) (Z u) from ⟨hz.trans_le hA.1.le,ha'⟩)
  obtain ⟨v,hv',hvz⟩ := intermediate_value_Icc hsu
    (hw.2.1.mono (Icc_subset_Icc hs.1 hu.2))
    (show b ∈ Icc (Z s) (Z u) from ⟨hz.trans_le hB.1.le,hb'.trans ha'⟩)
  have side (r y : ℝ) (hr : r ∈ Icc s u) (hrz : Z r = y) (hy : y ∈ Ioc (0:ℝ) (1/128)) :
      |X r-centre w y| < 1/16 := by
    have hq := hp r ⟨hs.1.trans hr.1,hr.2.trans hu.2⟩
    unfold g at hq
    rw [hrz] at hq
    apply trapped (δ := 0) hy (mul_pos (by norm_num) (smoothTransition.pos_of_pos (half_pos hy.1)))
    rwa [sub_zero]
  have ht1 := side t a ht ht' hA
  have hv1 := side v b hv' hvz hB
  rw [h1,abs_lt,amplitude] at ht1
  rw [h2,abs_lt,amplitude] at hv1
  have hsmall (r) (hr : r ∈ Icc s u) : |X r| ≤ 7/4096 := by
    have h3' := abs_lt.mp (hx r hr)
    rw [abs_le]
    constructor <;> linarith [(abs_lt.mp (hx t ht)).2,(abs_lt.mp (hx v hv')).1,
      h3'.1,h3'.2,ht1.1,hv1.2]
  obtain ⟨y,hy,hy'⟩ := between_extremes hv hB.1 hb' h3
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc ht.1
    (hw.2.1.mono (Icc_subset_Icc hs.1 (ht.2.trans hu.2)))
    (show y ∈ Icc (Z s) (Z t) from
      ⟨hz.trans_le (hB.1.le.trans hy.1),hy.2.trans_eq ht'.symm⟩)
  have hrx := hsmall r ⟨hr.1,hr.2.trans ht.2⟩
  have hmid := middle_rise ⟨hB.1.trans_le hy.1,hy.2.trans hA.2⟩
    (hrx.trans (by norm_num)) hy'
  have hlow := side_drop hA (hsmall t ht)
    (show |centre w a| = amplitude by rw [h1,abs_of_nonneg (by norm_num [amplitude])])
  have hh' : g r ≤ g t := Thread.later_rise hf h0 hb hs.1 hr.1 hr.2 (ht.2.trans hu.2)
  unfold g at hh'
  rw [hr',ht'] at hh'
  have hn1 : (n:ℝ) ≤ (4*a)⁻¹ := by
    unfold a;rw [at_row];linarith [(middle hm' (Nat.zero_le _)).1]
  have hn2 : (4*y)⁻¹ ≤ n+1 := by
    have hq : (4*b)⁻¹ ≤ n+1 := by
      unfold b;rw [at_row];linarith [(middle hm' hm').2]
    have hb0 : 0 < b := hB.1
    apply le_trans _ hq
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [hy.1]
  linarith [gap_size hn hn1 hn2 (show (0:ℝ) ≤ exp (-16*n) from (exp_pos _).le)]

end Descent
end Detours
