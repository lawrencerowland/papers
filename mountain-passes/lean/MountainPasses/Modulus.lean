import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal

namespace MountainPasses

/-! The normalized concave modulus of §1, its primitive U and the inverse rₕ of §3.
All interval hypotheses are local to [0,1]. -/

structure Modulus (ω : ℝ → ℝ) : Prop where
  continuous : ContinuousOn ω (Icc 0 1)
  mono : MonotoneOn ω (Icc 0 1)
  concave : ConcaveOn ℝ (Icc 0 1) ω
  zero : ω 0 = 0
  one : ω 1 = 1

def primitive (ω : ℝ → ℝ) (r : ℝ) : ℝ := ∫ u in (0:ℝ)..r, ω u

def radius (ω : ℝ → ℝ) := Function.invFunOn (primitive ω) (Icc 0 1)

/-- A nonnegative lower integral, so divergence really is +∞. -/
def reciprocal (ω : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / ω r)

def osgood (ω : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ r in Ioo (0:ℝ) 1, reciprocal ω r

namespace Modulus

variable {ω : ℝ → ℝ} (h : Modulus ω) {r a b ε : ℝ}
include h

theorem id_le (hr : r ∈ Icc (0:ℝ) 1) : r ≤ ω r := by
  have hl := h.concave.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  simpa only [smul_eq_mul,h.zero,h.one,mul_zero,mul_one,zero_add] using hl

theorem pos (hr : 0 < r) (hr' : r ≤ 1) : 0 < ω r :=
  hr.trans_le (h.id_le ⟨hr.le,hr'⟩)

theorem int (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable ω volume a b :=
  (h.continuous.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

theorem primitive_le (hr : r ∈ Icc (0:ℝ) 1) : primitive ω r ≤ r * ω r := by
  have hl := intervalIntegral.integral_mono_on hr.1 (h.int le_rfl hr.1 hr.2)
    (intervalIntegrable_const (c := ω r)) (fun t ht => h.mono
      (Icc_subset_Icc le_rfl hr.2 ht) hr ht.2)
  simpa only [primitive,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hl

theorem primitive_strict : StrictMonoOn (primitive ω) (Icc 0 1) := by
  intro a ha b hb hab
  have hp : 0 < ∫ t in a..b, ω t := by
    apply intervalIntegral.integral_pos hab (h.continuous.mono (Icc_subset_Icc ha.1 hb.2))
    · exact fun t ht => (h.pos (ha.1.trans_lt ht.1) (ht.2.trans hb.2)).le
    · exact ⟨b,right_mem_Icc.mpr hab.le,h.pos (ha.1.trans_lt hab) hb.2⟩
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.int le_rfl ha.1 ha.2)
    (h.int ha.1 hab.le hb.2)]
  exact lt_add_of_pos_right _ hp

theorem primitive_pos (hr : 0 < r) (hr' : r ≤ 1) : 0 < primitive ω r := by
  have he : primitive ω 0 = 0 := by simp [primitive]
  exact he.symm.trans_lt (h.primitive_strict (left_mem_Icc.mpr zero_le_one) ⟨hr.le,hr'⟩ hr)

theorem primitive_continuous : ContinuousOn (primitive ω) (Icc 0 1) := by
  have hint : IntegrableOn ω (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact h.continuous.integrableOn_Icc
  simpa only [uIcc_of_le zero_le_one, primitive] using
    intervalIntegral.continuousOn_primitive_interval hint

theorem radius_spec (hε : 0 < ε) (hε' : ε < primitive ω 1) :
    radius ω ε ∈ Ioo (0:ℝ) 1 ∧ primitive ω (radius ω ε) = ε := by
  have hzero : primitive ω 0 = 0 := by simp [primitive]
  have he : ε ∈ primitive ω '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one h.primitive_continuous
      ⟨hzero.trans_le hε.le,hε'.le⟩
  obtain ⟨hr,heq⟩ := Function.invFunOn_pos he
  change radius ω ε ∈ Icc (0:ℝ) 1 at hr
  change primitive ω (radius ω ε) = ε at heq
  exact ⟨⟨(h.primitive_strict.lt_iff_lt (left_mem_Icc.mpr zero_le_one) hr).mp
    (by rw [hzero,heq]; exact hε),
    (h.primitive_strict.lt_iff_lt hr (right_mem_Icc.mpr zero_le_one)).mp
    (by rw [heq]; exact hε')⟩,heq⟩

theorem radius_lt (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 < ε) (hε' : ε < primitive ω r) :
    radius ω ε < r := by
  obtain ⟨hρ,hρε⟩ := h.radius_spec hε (hε'.trans_le
    (h.primitive_strict.monotoneOn ⟨hr.le,hr'⟩ (right_mem_Icc.mpr zero_le_one) hr'))
  apply (h.primitive_strict.lt_iff_lt (Ioo_subset_Icc_self hρ) ⟨hr.le,hr'⟩).mp
  exact hρε.trans_lt hε'

theorem radius_tendsto :
    Tendsto (radius ω) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  have ht := h.primitive_pos one_pos le_rfl
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have hδ' := lt_min hδ one_pos
    have hp := h.primitive_pos hδ' (min_le_right _ _)
    filter_upwards [Ioo_mem_nhdsGT ht,Ioo_mem_nhdsGT hp] with ε h₁ h₂
    rw [Real.dist_eq,sub_zero,abs_of_pos (h.radius_spec h₁.1 h₁.2).1.1]
    exact (h.radius_lt hδ' (min_le_right _ _) h₂.1 h₂.2).trans_le (min_le_left _ _)
  · filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    exact (h.radius_spec hε.1 hε.2).1.1

end Modulus
end MountainPasses
