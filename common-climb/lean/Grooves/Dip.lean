import Grooves.PhaseBound
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Grid
variable {s : Spec} (G : Grid s) {i j : ℕ} {r t x y : ℝ} {p q u v : Plane}

def dip (i : ℕ) (p : Plane) :=
  G.h * (bump G.A.e (G.phase i p) * G.cost i p)

theorem dip_off (h : G.phase i p ≤ 0 ∨ 1 ≤ G.phase i p) : G.dip i p = 0 := by
  rw [dip,bump_zero G.A.ep h,zero_mul,mul_zero]

theorem dip_range (i : ℕ) (p : Plane) : G.dip i p ∈ Icc (0:ℝ) (2*G.h) := by
  rcases le_or_gt (rho p) s.a with h|h
  · rw [G.dip_off (Or.inl (G.phase_inner i h))]
    exact ⟨le_rfl,by linarith [G.hp]⟩
  have h₁ := bump_bounds G.A.ep (G.phase i p)
  have h₂ := G.cost_range i (s.ap.trans h)
  refine ⟨mul_nonneg G.hp.le (mul_nonneg h₁.1 h₂.1),?_⟩
  rw [dip,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2) G.hp.le

@[fun_prop] theorem dip_smooth (i : ℕ) : ContDiff ℝ ∞ (G.dip i) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases le_or_gt (rho p) 0 with h|h
  · have he : G.dip i =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [rho_cont.continuousAt.eventually (gt_mem_nhds (h.trans_lt s.ap))] with q hq
      exact G.dip_off (Or.inl (G.phase_inner i hq.le))
    exact contDiffAt_const.congr_of_eventuallyEq he
  exact contDiffAt_const.mul (((bump_smooth _).contDiffAt.comp p
    (G.phase_smooth i h)).mul (G.cost_smooth i h))

theorem dip_diff (hp : s.a ≤ rho p) (hq : s.a ≤ rho q)
    (ht : G.InCell i q) :
    G.dip i q - G.dip i p ≤ G.rate*euclidean.step p q := by
  have h₁ := (G.cost_range i (s.ap.trans_le hp)).1
  have h₂ := bump_bounds G.A.ep (G.phase i q)
  have h₃ := G.A.ep
  have h₄ := G.mp
  have h₅ := G.dp
  have hb : bump G.A.e (G.phase i q) - bump G.A.e (G.phase i p) ≤
      2*(1+G.A.e)^2*|G.phase i p-G.phase i q| := by
    rw [abs_sub_comm]
    exact (le_abs_self _).trans (bump_lip h₃ _ _)
  have hw := mul_le_mul (hb) (G.cost_width i (s.ap.trans_le hp)) h₁ (by positivity)
  have hk := mul_le_mul_of_nonneg_left (G.phase_estimate hp hq ht)
    (show 0 ≤ G.m*(2*(1+G.A.e)^2*(1+G.A.e)) by positivity)
  have hg : G.h*((bump G.A.e (G.phase i q)-bump G.A.e (G.phase i p))*G.cost i p) ≤
      G.m*(2*(1+G.A.e)^2*(1+G.A.e))*((1+G.d*G.K)*euclidean.step p q) := by
    exact (mul_le_mul_of_nonneg_left hw G.hp.le).trans (le_trans (le_of_eq (by unfold h;ring)) hk)
  have hf : bump G.A.e (G.phase i q)*(G.cost i q-G.cost i p) ≤ G.K*euclidean.step p q := by
    have hc := (le_abs_self _).trans ((abs_sub_comm (G.cost i q) (G.cost i p)).trans_le
      (G.cost_lip i hp hq))
    exact (mul_le_mul_of_nonneg_left hc h₂.1).trans
      (mul_le_of_le_one_left (mul_nonneg G.kn (step_nn _ _)) h₂.2)
  have hh := mul_le_mul_of_nonneg_left hf G.hp.le
  unfold dip rate lossRate
  unfold h at hg hh ⊢
  linarith only [hg,hh]

theorem dip_mirror (i : ℕ) (p : Plane) :
    G.dip i p+G.dip i (reflect p) = 2*G.h*bump G.A.e (G.phase i p) := by
  rw [dip,dip,G.phase_reflect,cost,cost,dir_reflect,G.A.opening_reflect]
  ring

end Grid

end Sharp
end Grooves
