import Climb.Witness
import Climb.Limit
import Climb.Support
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours Detours.Descent
namespace Climb


variable {i j : Bool} {x y s t d b c : ℝ} {T : Trip frame P Q d}

theorem middle (T : Trip frame P Q d) (hd : d ≤ 5) (ht : t ∈ Icc (0:ℝ) d) :
    |(T.go t).1| ≤ 1.5 := by linarith [east_bound T ht]

theorem shore (hf : billed (hill i) T b) (hd : d ≤ 5) (hs : s ∈ Icc (0:ℝ) d)
    (hy : (T.go s).2 ≤ -0.5) : 800 - hill i (T.go s) + (799.785 - 400) ≤ b := by
  obtain ⟨t,ht,hk⟩ := visits T hs.2 hy (by norm_num)
  obtain ⟨u,hu,hl⟩ := visits T ht.2 (show (T.go t).2 ≤ 0 by linarith) (by norm_num)
  have hh := two_drops T hf hs.1 ht.1 hu.1 hu.2
  have hx := middle T hd ⟨hs.1.trans ht.1,ht.2⟩
  have hv : hill i (T.go u) ≤ 400 := by
    change hill i ((T.go u).1,(T.go u).2) ≤ 400
    rw [hl]
    exact valley i _
  have hw : 799.785 ≤ hill i (T.go t) := by
    simp only [hill,hk,at3L,edge_one (by linarith : |(T.go t).1| ≤ 1.6),one_mul,bank]
    linarith [(abs_le.mp hx).1]
  rw [peakL] at hh
  linarith

theorem penalty (hf : billed (hill i) T b) (hd : d ≤ 5)
    (hc : ∀ x, 2 + 2*|x| ≤ d → c ≤ loss x + cut i x) : 400 + c - 0.03 ≤ b := by
  obtain ⟨s,hs,hy⟩ := visits T T.nonneg (show (T.go 0).2 ≤ -0.75 by rw [T.start];norm_num [P])
    (by norm_num)
  have h := shore hf hd hs (by linarith)
  have hx := middle T hd hs
  have he : hill i (T.go s) = bank (T.go s).1 - loss (T.go s).1 - cut i (T.go s).1 := by
    simp only [hill,hy,atFirst,edge_one (by linarith : |(T.go s).1| ≤ 1.6),one_mul,bed]
  rw [he,bank] at h
  linarith [(abs_le.mp hx).2,hc _ (east_bound T hs)]

theorem short_range (hf : fits (hill i) d b) (hd : d ≤ 4.7) : 410 < b := by
  obtain ⟨T,hT⟩ := hf
  have h₁ := penalty (T := T) (i := i) (b := b) hT (by linarith) (c := 11) (by
    intro x hx
    have hm : x ∈ Icc (-1.5:ℝ) 1.4 := ⟨by linarith [neg_le_abs x],by linarith [le_abs_self x]⟩
    linarith [loss_high hm,(cut_range i x).1])
  linarith

theorem early_A (hf : fits (hill false) d b) (hb : b ≤ 414) : 4.4 < d := by
  obtain ⟨T,hT⟩ := hf
  by_contra! hd
  have h := penalty (T := T) (i := false) (b := b) hT (by linarith) (c := 15) (by
    intro x hx
    have hm : x ∈ Icc (-1.5:ℝ) 1.4 := ⟨by linarith [neg_le_abs x],by linarith [le_abs_self x]⟩
    rw [loss_mid hm,before (by norm_num) (show x ≤ 1.2 by linarith [le_abs_self x])]
    norm_num [cut])
  linarith

theorem early_B (hf : fits (hill true) d b) (hb : b ≤ 414) : 4.6 < d := by
  obtain ⟨T,hT⟩ := hf
  by_contra! hd
  have h := penalty (T := T) (i := true) (b := b) hT (by linarith) (c := 15) (by
    intro x hx
    have hm : x ∈ Icc (-1.5:ℝ) 1.4 := ⟨by linarith [neg_le_abs x],by linarith [le_abs_self x]⟩
    rw [loss_mid hm,cut,if_pos rfl,before (by norm_num) (show x ≤ 1.3 by linarith [le_abs_self x])]
    linarith)
  linarith

theorem disputed (hf : billed (hill i) T b) (hd : d ≤ 5) (hs : s ∈ Icc (0:ℝ) d)
    (he : hill i (T.go s) ≠ hill j (T.go s)) : 4.4 ≤ d ∧ 410 ≤ b := by
  obtain ⟨hx,hy,hh⟩ := changes (show hill i ((T.go s).1,(T.go s).2) ≠
    hill j ((T.go s).1,(T.go s).2) from he)
  refine ⟨by linarith [east_bound T hs,hx.1,le_abs_self (T.go s).1],?_⟩
  rcases hy with hy|hy
  · have hl : hill i (T.go s) < 789 := (hh i).2
    linarith [shore hf hd hs (by linarith [hy.2])]
  have hh' := through T hs
  generalize (T.go s).1 = x, (T.go s).2 = y at hx hy hh'
  linarith [hx.1,hy.1,neg_le_abs (-1-x),neg_le_abs (-1-y),le_abs_self (x-1),le_abs_self (y-1)]

end Climb
