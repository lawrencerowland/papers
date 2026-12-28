import Grooves.Summit
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Summit
variable {s : Spec} (S : Summit s) {i j : ℕ} {r t x y : ℝ} {p q u v : Plane}

theorem outsideStep_in (h : rho p ≤ s.R) : S.outsideStep p = 0 :=
  rise_lo S.ap (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr s.Rs.le))

theorem outsideStep_out (h : 1 ≤ rho p) : S.outsideStep p = 1 :=
  rise_hi S.ap ((le_div_iff₀ (sub_pos.mpr s.Rs)).mpr (by linarith))

@[fun_prop] theorem outsideStep_smooth : ContDiff ℝ ∞ S.outsideStep := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases lt_or_ge (rho p) s.R with h|h
  · have he : S.outsideStep =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [rho_cont.continuousAt.eventually (gt_mem_nhds h)] with q hq
      exact S.outsideStep_in hq.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  exact (rise_smooth _).contDiffAt.comp p
    (((rho_smoothAt (s.Rp.trans_le h)).sub contDiffAt_const).div_const _)

@[fun_prop] theorem height_smooth : ContDiff ℝ ∞ S.height := by
  unfold height base
  fun_prop

theorem height_in (hp : rho p ≤ s.R) :
    S.height p = S.base (S.G.gauge p)-S.G.depth p := by
  rw [height,S.outsideStep_in hp,mul_zero,sub_zero]

theorem height_out (hp : s.R ≤ rho p) :
    S.height p = S.base s.R-S.fall*S.outsideStep p := by
  rw [height,S.G.gauge_outer hp,S.G.depth_outer hp,sub_zero]

theorem outside (hp : 1 ≤ rho p) : S.height p = -s.η := by
  rw [S.height_out (s.Rs.le.trans hp),S.outsideStep_out hp,fall]
  ring

theorem collar (hp : s.R ≤ rho p) (hq : rho p ≤ rho q) : S.height q ≤ S.height p := by
  rw [S.height_out hp,S.height_out (hp.trans hq)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (rise_mono S.ap
    (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr s.Rs.le))) S.fall_pos.le) _

theorem strict (hp : s.R ≤ rho p) (hq : rho p < rho q) (hu : rho p < 1) :
    S.height q < S.height p := by
  have hw := sub_pos.mpr s.Rs
  have hn : 0 ≤ (rho p-s.R)/(1-s.R) := div_nonneg (sub_nonneg.mpr hp) hw.le
  have hl : (rho p-s.R)/(1-s.R) < 1 := (div_lt_iff₀ hw).mpr (by linarith)
  rw [S.height_out hp,S.height_out (hp.trans hq.le)]
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ S.fall_pos
  rcases le_total 1 (rho q) with h|h
  · rw [S.outsideStep_out h,← rise_hi S.ap (le_refl (1:ℝ))]
    exact rise_strict S.ap S.asmall ⟨hn,hl.le⟩ (right_mem_Icc.mpr zero_le_one) hl
  apply rise_strict S.ap S.asmall ⟨hn,hl.le⟩
  · exact ⟨div_nonneg (sub_nonneg.mpr (hp.trans hq.le)) hw.le,(div_le_iff₀ hw).mpr (by linarith)⟩
  exact div_lt_div_of_pos_right (by linarith) hw

theorem inner_lip (hp : rho p ≤ s.R) (hq : rho q ≤ s.R) :
    |S.height p-S.height q| ≤ s.L*euclidean.step p q := by
  rw [S.height_in hp,S.height_in hq,base,base,abs_le]
  have h₁ := abs_le.mp (S.spare p q hp hq)
  have h₂ := abs_le.mp (S.G.depth_lip p q)
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem outer_lip (hp : s.R ≤ rho p) (hq : s.R ≤ rho q) :
    |S.height p-S.height q| ≤ s.L*euclidean.step p q := by
  have hw := sub_pos.mpr s.Rs
  rw [S.height_out hp,S.height_out hq,sub_sub_sub_cancel_left,abs_sub_comm,← mul_sub,
    abs_mul,abs_of_pos S.fall_pos,outsideStep,outsideStep]
  apply (mul_le_mul_of_nonneg_left (rise_lip S.ap _ _) S.fall_pos.le).trans
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hw,← mul_assoc,
    ← mul_div_assoc,div_le_iff₀ hw]
  have h := mul_le_mul S.fall_bound (rho_lip p q) (abs_nonneg _) (mul_nonneg s.lp.le hw.le)
  linarith only [h]

theorem slope (p q : Plane) : |S.height p-S.height q| ≤ s.L*euclidean.step p q :=
  glue_radius (fun _ _ => S.inner_lip) (fun _ _ => S.outer_lip) p q

end Summit

end Sharp
end Grooves
