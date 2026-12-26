import Water.EdgePoint

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! On a column in the transition region the effective dial is
a weighted one. On successive upward crossings of the critical
dial, the weights have strictly increased. Between them the
oscillation returns to a smaller value. -/

def shading (k x r : ℝ) := S (2 - x*(2*k-r))
def factor (k x r : ℝ) := (readingAt r-99)*shading k x r
def allowance (k : ℝ) := shading k (2*moment k 12) firstEdge / 8

theorem first_range : firstEdge ∈ season := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := order_turns
  exact ⟨by linarith,by linarith⟩

theorem start_positive (hk : Window k) :
    0 < 2 - 2*moment k 12*(2*k-firstEdge) := by
  have hp : 0 < 2*k-12 := by linarith [hk.big]
  rw [moment,show 2*(2*k-12)⁻¹*(2*k-firstEdge)=2*(2*k-firstEdge)/(2*k-12) by
    field_simp]
  exact sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith [order_turns.1]))

theorem has_allowance (hk : Window k) : allowance k ∈ Ioc (0:ℝ) (1/8) :=
  ⟨div_pos (smoothTransition.pos_of_pos (start_positive hk)) (by norm_num),
    div_le_div_of_nonneg_right (smoothTransition.le_one _) (by norm_num)⟩

theorem weights (hk : Window k)
    (hx : moment k firstEdge < x) (hx' : x < 2*moment k 12) :
    8*allowance k ≤ shading k x firstEdge ∧
    ∀ s > firstEdge, shading k x firstEdge < shading k x s := by
  have hp : 0 < 2*k-firstEdge := by linarith [hk.big,first_range.2]
  have h₀ : 0 < x := (moment_bounds hk first_range).1.trans hx
  have ho : 2-2*moment k 12*(2*k-firstEdge) < 2-x*(2*k-firstEdge) :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right hx' hp) 2
  have ha : 2-x*(2*k-firstEdge) < 1 := by
    rw [moment,inv_eq_one_div] at hx
    linarith [(div_lt_iff₀ hp).mp hx]
  constructor
  · rw [allowance,mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
    exact smoothTransition.monotone ho.le
  intro s hs
  have h₁ := (start_positive hk).trans ho
  have h₂ : 2-x*(2*k-firstEdge) < 2-x*(2*k-s) := by nlinarith
  have hb := step_strict (show 2-x*(2*k-firstEdge) ∈ Icc (0:ℝ) 1 from ⟨h₁.le,ha.le⟩)
    (show min (2-x*(2*k-s)) 1 ∈ Icc (0:ℝ) 1 from
      ⟨by exact le_min (h₁.trans h₂).le zero_le_one,min_le_right _ _⟩)
    (lt_min h₂ ha)
  exact hb.trans_le (smoothTransition.monotone (min_le_left _ _))


theorem find_overlap (hk : Window k)
    (hx : moment k firstEdge < x) (hx' : x < 2*moment k 12) :
    ∃ r ∈ season, ∃ s ∈ season, 99+allowance k < readingAt r ∧
      readingAt r < 199/2 ∧ 199/2 < readingAt s ∧ factor k x r = factor k x s := by
  obtain ⟨ha,hb⟩ := weights hk hx hx'
  obtain ⟨h₀,h₁,h₂,h₃⟩ := order_turns
  obtain ⟨he,hf,hg⟩ := repeated
  have hd := (has_allowance hk).1
  have hm : Continuous (factor k x) := by
    unfold factor readingAt Movie.dial shading;fun_prop
  have h₄ : factor k x firstEdge < shading k x (10*π) / 2 := by
    rw [factor,he]
    linarith [hb _ h₁]
  have h₅ : factor k x firstEdge < factor k x nextEdge := by
    rw [factor,factor,he,hf]
    linarith [hb _ (h₁.trans h₂)]
  have h₆ : allowance k < factor k x firstEdge := by
    rw [factor,he];linarith
  have ht := (hm.tendsto firstEdge).mono_left (nhdsWithin_le_nhds (s := Ioi firstEdge))
  obtain ⟨s,hs,hs',hs₁,hs₂,hs₃⟩ := (after_edge.and
    ((show ∀ᶠ s : ℝ in 𝓝[>] firstEdge, s ∈ Ioo firstEdge (10*π)
      from Ioo_mem_nhdsGT h₁).and ((ht.eventually_lt_const h₄).and
        ((ht.eventually_lt_const h₅).and (ht.eventually_const_lt h₆))))).exists
  have hi : factor k x (10*π) ≤ factor k x s := by
    have hn : 0 ≤ shading k x (10*π) := smoothTransition.nonneg _
    rw [factor,hg];linarith
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc h₂.le hm.continuousOn
    (show factor k x s ∈ Icc (factor k x (10*π)) (factor k x nextEdge) from ⟨hi,hs₂.le⟩)
  have hh : shading k x (10*π) ≤ shading k x r :=
    smoothTransition.monotone (by nlinarith [(moment_bounds hk first_range).1,hr.1])
  have hn : 0 ≤ shading k x r := smoothTransition.nonneg _
  have hl : shading k x r ≤ 1 := smoothTransition.le_one _
  refine ⟨r,⟨by linarith [hr.1],by linarith [hr.2]⟩,s,
    ⟨by linarith [hs'.1],by linarith [hs'.2]⟩,?_,?_,hs,hr'⟩
  · by_contra! he'
    rw [← hr',factor] at hs₃
    nlinarith [mul_le_mul_of_nonneg_right (show readingAt r-99 ≤ allowance k by linarith) hn]
  by_contra! he'
  rw [← hr',factor] at hs₁
  nlinarith [mul_le_mul_of_nonneg_right (show 1/2 ≤ readingAt r-99 by linarith) hn]

end Water.Track
