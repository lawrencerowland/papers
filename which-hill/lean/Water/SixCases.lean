import Water.Collision

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.SixCases
open Paired Paired.Sard

open Last Echo Together
open Thread (finiteAt optimum)

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

/-! Two motions, joined at their common straight setting.
Both summands are jointly smooth. At most one ever differs
from the reference terrain at any given parameter. -/

def landscape (u : ℝ) : Plane → ℝ :=
  Thread.terrain u + RootRidge.terrain u - Last.hill 0

theorem left (hu : u ≤ 99) : landscape u = RootRidge.terrain u := by
  rw [landscape,Thread.still hu,add_sub_cancel_left]

theorem right (hu : 99 ≤ u) : landscape u = Thread.terrain u := by
  rw [landscape,RootRidge.still hu,add_sub_cancel_right]

theorem varies : ContDiff ℝ ∞ (fun p : ℝ × Plane => landscape p.1 p.2) := by
  have hc : ContDiff ℝ ∞ (fun p : ℝ × Plane => Last.hill 0 p.2) :=
    by
      rw [← Thread.still (le_refl 99)]
      exact (Thread.actual 99).smooth.comp contDiff_snd
  exact (Thread.motion.add RootRidge.motion).sub hc

theorem model (u : ℝ) : ∃ R : RowLaw, landscape u = R.terrain := by
  rcases le_total u 99 with h|h
  · exact ⟨RootRidge.rule u,left h⟩
  exact ⟨Thread.rule u,right h⟩

theorem observed (u v : ℝ) : same (landscape u) (landscape v) := by
  obtain ⟨A,h⟩ := model u
  obtain ⟨B,k⟩ := model v
  rw [h,k]
  exact A.records B

theorem peaks (u : ℝ) : Admissible (landscape u) ∧
    link (landscape u) 400 ∧ bestPass (landscape u) = 400 := by
  obtain ⟨A,h⟩ := model u
  rw [h]
  exact ⟨A.actual,A.fixed_pass⟩

theorem continuous_case (u : ℝ) : 400 ∈ floors (landscape u) ↔ u ≤ 199/2 := by
  rcases le_total u 99 with h|h
  · rw [left h]
    exact iff_of_true (payable (RootRidge.actual u) (RootRidge.balanced u)) (by linarith)
  rw [right h,Thread.crossing_iff]

theorem finite_case (u : ℝ) : finiteAt (landscape u) 400 ↔ u ∈ Ico (98:ℝ) (199/2) := by
  rcases le_total u 99 with h|h
  · rw [left h]
    refine ⟨fun he => ⟨le_of_not_gt fun hu => RootRidge.no_short hu he,by linarith⟩,
      fun he => ?_⟩
    rcases he.1.eq_or_lt with hu|hu
    · subst u;exact RootRidge.finite_walk
    exact finite (RootRidge.actual u) (from_smooth (RootRidge.easy hu))
  rw [right h,Thread.finite_iff,mem_Ico,and_iff_right (by linarith : 98 ≤ u)]

theorem budget_case (u : ℝ) : feasible (landscape u) 400 ↔ u ≤ cutoff := by
  rcases le_total u 99 with h|h
  · rw [left h]
    exact iff_of_true (RootRidge.balanced u) (h.trans endpoint.1.1.le)
  rw [right h,exact_cutoff]

theorem both_strict {u : ℝ} (h : both (landscape u)) : 98 < u := by
  have he := ((finite_case u).mp (finite (peaks u).1 h)).1
  refine he.lt_of_ne fun hu => ?_
  subst u
  rw [left (by norm_num : (98:ℝ) ≤ 99)] at h
  exact RootRidge.incompatible h

theorem smooth_case (u : ℝ) : optimum (landscape u) ↔ u ∈ Ioc (98:ℝ) cutoff := by
  refine ⟨fun he => ⟨both_strict (from_smooth he),(budget_case u).mp (optimum_feasible he)⟩,
    fun he => ?_⟩
  rcases le_total u 99 with h|h
  · rw [left h];exact RootRidge.easy he.1
  rw [right h];exact (smooth_cutoff u).mpr he.2

theorem together_case (u : ℝ) : both (landscape u) ↔ u ∈ Ioc (98:ℝ) cutoff :=
  ⟨fun h => ⟨both_strict h,(budget_case u).mp (afford h)⟩,
    fun h => from_smooth ((smooth_case u).mpr h)⟩

theorem six_results :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => landscape p.1 p.2) ∧
    (∀ u v, same (landscape u) (landscape v)) ∧
    cutoff ∈ Ioo (99:ℝ) (199/2) ∧
    ∀ u, Admissible (landscape u) ∧ link (landscape u) 400 ∧ bestPass (landscape u) = 400 ∧
      (400 ∈ floors (landscape u) ↔ u ≤ 199/2) ∧
      (finiteAt (landscape u) 400 ↔ u ∈ Ico (98:ℝ) (199/2)) ∧
      (feasible (landscape u) 400 ↔ u ≤ cutoff) ∧
      (both (landscape u) ↔ u ∈ Ioc (98:ℝ) cutoff) ∧
      (optimum (landscape u) ↔ u ∈ Ioc (98:ℝ) cutoff) :=
  ⟨varies,observed,endpoint.1,fun u =>
    ⟨(peaks u).1,(peaks u).2.1,(peaks u).2.2,continuous_case u,finite_case u,
      budget_case u,together_case u,smooth_case u⟩⟩

end Water.SixCases
