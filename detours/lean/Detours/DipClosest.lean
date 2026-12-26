import Detours.DipAnchors

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {s t d δ : ℝ} {N M : Plan}

/-- A continuous lateral coordinate has a value between zero and
    every other value. Choose a time where it is nearest to zero. -/
theorem closest {g : ℝ → ℝ} (hg : Continuous g) (hst : s ≤ t) :
    ∃ r ∈ Icc s t, ∀ x ∈ Icc s t, g r ∈ uIcc 0 (g x) := by
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hst) hg.abs.continuousOn
  refine ⟨r,hr,?_⟩
  intro x hx
  have he : |g r| ≤ |g x| := hm hx
  have h0 (h : (0:ℝ) ∈ uIcc (g r) (g x)) : g r = 0 := by
    obtain ⟨u,hu,hh⟩ := intermediate_value_uIcc hg.continuousOn h
    have hl : |g r| ≤ |g u| := hm (ordConnected_Icc.uIcc_subset hr hx hu)
    rw [hh,abs_zero] at hl
    exact abs_eq_zero.mp (hl.antisymm (abs_nonneg _))
  rw [mem_uIcc]
  rcases le_total 0 (g x) with h|h
  · left
    rw [abs_of_nonneg h] at he
    exact ⟨le_of_not_gt (fun z => z.ne (h0 (mem_uIcc.mpr (Or.inl ⟨z.le,h⟩)))),
      (le_abs_self _).trans he⟩
  right
  rw [abs_of_nonpos h] at he
  exact ⟨by linarith [neg_le_abs (g r)],
    le_of_not_gt (fun z => z.ne' (h0 (mem_uIcc.mpr (Or.inr ⟨h,z.le⟩))))⟩

variable (T : Trip (dry (hills N) (400-δ)) P Q d)

theorem pin (hN : N 32 = 1) (h : δ < slackY) (hst : s ≤ t)
    (hs : Y (T.go s) ≤ edgeY) (ht : Y (T.go t) = 1/128)
    (i : ℕ) (hi : i ≤ 1) :
    ∃ u ∈ Icc s t, |(T.go u).2 - (-1:ℝ)^i * amplitude| < amplitude+margin := by
  let y := Waves.row 32 (N 32) i
  have hy : y ∈ Icc (1/160:ℝ) (1/128) := by
    unfold y
    interval_cases i <;> norm_num [Waves.row,mark,hN]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hst
    (Y_cont.comp T.lipschitz.continuous).continuousOn
    (show y ∈ Icc ((Y ∘ T.go) s) ((Y ∘ T.go) t) from
      ⟨hs.trans ((by norm_num [edgeY] : edgeY ≤ 1/160).trans hy.1),hy.2.trans_eq ht.symm⟩)
  have hh := narrow_tip hy h (T.inside u) he
  unfold y at hh
  rw [extreme (by norm_num : 32 ≤ (32:ℕ)) hN.ge (hi.trans hN.ge)] at hh
  exact ⟨u,hu,hh⟩

theorem central (hN : N 32 = 1) (h : δ < slackY) (hst : s ≤ t)
    (hs : Y (T.go s) ≤ edgeY) (ht : Y (T.go t) = 1/128) :
    ∃ r ∈ Icc s t, |(T.go r).2| ≤ margin ∧
      ∀ u ∈ Icc s t, (T.go r).2 ∈ uIcc 0 (T.go u).2 := by
  obtain ⟨r,hr,hm⟩ := closest (g := fun x => (T.go x).2)
    T.lipschitz.continuous.snd hst
  obtain ⟨u,hu,hu'⟩ := pin T hN h hst hs ht 0 (by norm_num)
  obtain ⟨v,hv,hv'⟩ := pin T hN h hst hs ht 1 le_rfl
  refine ⟨r,hr,abs_le.mpr ⟨?_,?_⟩,hm⟩
  · rw [pow_zero,one_mul,abs_lt] at hu'
    rcases mem_uIcc.mp (hm u hu) with h|h <;>
      linarith [h.1,hu'.1,show 0 < margin by norm_num [margin]]
  rw [pow_one,neg_one_mul,abs_lt] at hv'
  rcases mem_uIcc.mp (hm v hv) with h|h <;>
    linarith [h.2,hv'.2,show 0 < margin by norm_num [margin]]

end Descent
end Detours
