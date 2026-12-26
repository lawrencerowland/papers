import Water.Spot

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
/-! The comparison can be read in metres, independently of how the
smooth dial was parametrised. Use either the maximum vertical change
or the absolute change at the one marked point. -/

def excess (u : ℝ) := |landscape u pin - landscape 98 pin|
def accuracy (A d : ℝ) := max (√A) (slack d)

theorem slack_nonneg (hd : d ∈ Ico (0:ℝ) 1) : 0 ≤ slack d := by
  rw [slack]
  split
  next h => exact (inv_pos.mpr (log_height ⟨h,hd.2⟩).1).le
  exact le_rfl

theorem compare_width :
    ∃ α > (0:ℝ), ∃ β > (0:ℝ), ∀ u ∈ Icc (98:ℝ) 99, ∀ d ∈ Ico (0:ℝ) 1,
      ∀ A ∈ Icc (excess u) (vertical u 98),
      α * width u d ≤ accuracy A d ∧ accuracy A d ≤ β * width u d := by
  obtain ⟨c,hc,hl⟩ := lower_vertical
  obtain ⟨C,hC,hh⟩ := upper_vertical
  have hx : (98:ℝ) ∈ Icc (98:ℝ) 99 := by norm_num
  refine ⟨min 1 (√c),by positivity,max 1 (√C),by positivity,fun u hu d hd A ha => ?_⟩
  have hz : |gain u-gain 98| = 1-gain u := by
    rw [gain_one le_rfl,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (gain_bound u).2)]
  have h₁ := hl u hu 98 hx
  have h₂ := hh u hu 98 hx
  rw [hz] at h₁ h₂
  have he := sqrt_le_sqrt (h₁.trans ha.1)
  have hf := sqrt_le_sqrt (ha.2.trans h₂)
  rw [sqrt_mul hc.le] at he
  rw [sqrt_mul hC.le] at hf
  unfold accuracy width
  rw [mul_max_of_nonneg _ _ (show 0 ≤ min 1 (√c) by positivity),
    mul_max_of_nonneg _ _ (show 0 ≤ max 1 (√C) by positivity)]
  exact ⟨max_le_max ((mul_le_mul_of_nonneg_right (min_le_right ..) (sqrt_nonneg _)).trans he)
    (mul_le_of_le_one_left (slack_nonneg hd) (min_le_left ..)),
    max_le_max (hf.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sqrt_nonneg _)))
      (le_mul_of_one_le_left (slack_nonneg hd) (le_max_left ..))⟩

theorem sharp_metres :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ u ∈ Icc (98:ℝ) 99, ∀ d ∈ Ico (0:ℝ) 1,
      ∀ A ∈ Icc (excess u) (vertical u 98), accuracy A d ∈ Ioc 0 δ →
      ∃ r, IsLeast {z | limited (landscape u) 400 (400+d) z} r ∧
        c / accuracy A d ≤ r ∧ r ≤ C / accuracy A d := by
  obtain ⟨α,hα,β,hβ,h⟩ := compare_width
  obtain ⟨c,hc,C,hC,h'⟩ := sharp
  refine ⟨c*α,by positivity,C*β,by positivity,α/512,by positivity,
    fun u hu d hd A ha hr => ?_⟩
  obtain ⟨hl,hh⟩ := h u hu d hd A ha
  have hw : 0 < width u d := pos_of_mul_pos_right (hr.1.trans_le hh) hβ.le
  have hm : width u d ≤ 1/512 := le_of_mul_le_mul_left
    (by linarith [hr.2] : α * width u d ≤ α * (1/512)) hα
  obtain ⟨r,hmin,h₁,h₂⟩ := h' u hu d hd ⟨hw,hm⟩
  refine ⟨r,hmin,le_trans ?_ h₁,h₂.trans ?_⟩
  · rw [div_le_div_iff₀ hr.1 hw]
    linarith only [mul_le_mul_of_nonneg_left hl hc.le]
  rw [div_le_div_iff₀ hw hr.1]
  linarith only [mul_le_mul_of_nonneg_left hh hC.le]


theorem gate {F : ℝ → ℝ} (hc : Continuous F) (hk : F 98 < a) (he : 0 < x) :
    ∃ v, F v < a ∧ v ∈ Ioo (98:ℝ) (98+x) ∧ v ∈ Ioo (98:ℝ) 99 := by
  have hv : ∀ᶠ v : ℝ in 𝓝[>] 98, F v < a :=
    (hc.continuousWithinAt (x := 98)).eventually (gt_mem_nhds hk)
  exact (hv.and ((show ∀ᶠ t : ℝ in 𝓝[>] 98,
    t ∈ Ioo 98 (98+x) from Ioo_mem_nhdsGT (by linarith)).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 98, t ∈ Ioo 98 99 from Ioo_mem_nhdsGT (by norm_num)))).exists

/-- Even an entire map correct to any strictly positive vertical error
can be consistent with no finite exact-budget walk, or with one whose
minimum length exceeds any prescribed distance. -/
theorem indistinguishable (he : 0 < a) (R : ℝ) :
    ¬ Together.both (landscape 98) ∧ ∃ v ∈ Ioc (98:ℝ) 99,
      same (landscape v) (landscape 98) ∧ vertical v 98 < a ∧
      Thread.optimum (landscape v) ∧
      ∃ r > R, IsLeast {z | limited (landscape v) 400 400 z} r := by
  obtain ⟨e,he',h⟩ := nearby R
  obtain ⟨L,_,hL⟩ := upper_vertical
  have hc : Continuous (fun x => L * |gain x-gain 98|) := by unfold gain;fun_prop
  have hk : L * |gain 98-gain 98| < a := by
    rw [sub_self,abs_zero,mul_zero];exact he
  obtain ⟨v,hv',hv₁,hv₂⟩ := gate hc hk he'
  refine ⟨sixth.2.2,v,Ioo_subset_Ioc_self hv₂,observed v 98,?_,h v hv₁⟩
  exact (hL v (Ioo_subset_Icc_self hv₂) 98 (by norm_num)).trans_lt hv'

end Water.Fare
