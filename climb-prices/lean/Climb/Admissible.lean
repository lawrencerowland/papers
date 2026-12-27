import Climb.Plateau
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb


variable {x y : ℝ} {i : Bool}

theorem only_summits (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (hill i) frame (x,y)) :
    (x,y) = ((-1:ℝ),(-1:ℝ)) ∨ (x,y) = ((1:ℝ),(1:ℝ)) := by
  have hi := interior hz hm
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  have hy : y ∈ Ioo (-2:ℝ) 2 := hi.2
  have hc := max_column hi hm
  rcases lt_trichotomy y (-1) with h|e|h
  · exact (no_up hc (part0 i hx) hy.1.le h).elim
  · subst y
    exact .inl (Prod.ext (summit hi hm okN (at0R i)) rfl)
  rcases le_or_gt y (-0.75) with h₁|h₁
  · exact (no_down hc (south_down i hx) h h₁).elim
  rcases le_or_gt y (-0.5) with h₂|h₂
  · exfalso
    rcases lt_or_ge (loss x) 0 with hn|hn
    · exact no_down hc (part2down i hn) h₁ h₂
    rcases h₂.eq_or_lt with e|h₂'
    · subst y
      exact bank_excluded hi hm hn (at3L i)
    rcases hn.eq_or_lt with he|hp
    · apply flat_excluded (a := -0.9) (j := i) hi hm he.symm ⟨by linarith,by linarith⟩
      intro s t ht
      rw [sub_neg_eq_add]
      exact row2 i s ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact no_up hc (part2up i hp) h₁.le h₂'
  rcases le_or_gt y 0 with h₃|h₃
  · exact (no_down hc (part3 i hx) h₂ h₃).elim
  rcases lt_trichotomy y 1 with h₄|e|h₄
  · exact (no_up hc (part4 i hx) h₃.le h₄).elim
  · subst y
    exact .inr (Prod.ext (summit hi hm okP (at4R i)) rfl)
  rcases le_or_gt y 1.5 with h₅|h₅
  · exact (no_down hc (north_down i hx) h₄ h₅).elim
  exfalso
  rcases le_or_gt y 1.75 with h₆|h₆
  · rcases lt_or_ge (loss x) 0 with hn|hn
    · exact no_down hc (part6down i hn) h₅ h₆
    rcases h₆.eq_or_lt with e|h₆'
    · subst y
      exact bank_excluded hi hm hn (at7L i)
    rcases hn.eq_or_lt with he|hp
    · apply flat_excluded (a := 1.35) (j := !i) hi hm he.symm ⟨by linarith,by linarith⟩
      intro s t ht
      exact row6 i s ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact no_up hc (part6up i hp) h₅.le h₆'
  exact no_down hc (part7 i hx) h₆ hy.2.le

theorem peakL (i : Bool) : hill i (-1,-1) = 800 := by
  rw [hill]
  simp only [edge_one (by norm_num : |(-1:ℝ)| ≤ 1.6),at0R]
  norm_num [top]

theorem peakR (i : Bool) : hill i (1,1) = 800 := by
  rw [hill]
  simp only [edge_one (by norm_num : |(1:ℝ)| ≤ 1.6),at4R]
  norm_num [top]

theorem admissible (i : Bool) : Admissible (hill i) := by
  refine ⟨smooth i,fun _ => rim i,fun _ => pos i,peakL i,peakR i,?_⟩
  rintro ⟨x,y⟩ hp
  refine ⟨only_summits hp,fun h => ?_⟩
  have he : hill i (x,y) = 800 := by
    rcases h with h|h
    · rw [h,peakL]
    rw [h,peakR]
  apply IsMaxOn.localize
  intro p hp'
  rw [he]
  exact ceiling i hp'

end Climb
