import Grooves.TiltAxis
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Tilt
open Route
variable (A : Tilt) (B : Pulse) {n i : ℕ} {x y t a b d e : ℝ} {p q u v : Plane} {N : Ruler}

def invProbe (x : ℝ) (p : Plane) :=
  (branch x (1+p.1),axis (branch x (1+p.1))+p.2)

theorem invert_probe (x y : ℝ) : invProbe x (probe (x,y)) = (x,y) := by
  simp [invProbe,probe,offset,branch_self]

theorem back_probe (x : ℝ) (hp : rho p < 1/4) : probe (invProbe x p) = p := by
  have hh := (rho_x p).trans hp.le
  have h : 0 ≤ 1+p.1 := by linarith [(abs_le.mp hh).1]
  simp [invProbe,probe,offset,branch_sq x h]

@[fun_prop] theorem invProbe_cont (x : ℝ) : Continuous (invProbe x) := by
  have hh := axis_smooth.continuous
  unfold invProbe
  fun_prop

def localH (p : Plane) := 800-rho p^2-B.b (rho p^2)*(1-A.fan.opening 0 (direction p))

theorem local_eq (x : ℝ) (hp : rho p < 1/4) :
    A.mapH B (invProbe x p) = A.localH B p := by
  have h : r2 (invProbe x p).1 (invProbe x p).2 = rho p^2 := by
    rw [← rho2,back_probe x hp]
  have hl : rho p^2 ≤ 1/16 := by nlinarith [rho_nonneg p]
  have he := A.cap B (h.trans_le hl)
  simp only [Prod.mk.eta] at he
  rw [he,h,cut,h,back_probe x hp];rfl

theorem local_ray (hu : rho u = 1) (ht : 0 < t) :
    A.localH B (t • u) = 800-t^2-B.b (t^2)*(1-A.fan.opening 0 u) := by
  rw [localH,dir_scaled hu ht,rho_scale _ ht.le,hu,mul_one]

theorem local_max_dir (hu : rho u = 1) (ht : 0 < t)
    (hm : IsLocalMax (A.localH B) (t • u)) (hb : 0 < B.b (t^2)) :
    A.fan.opening 0 u = 1 := by
  apply A.fan.opening_max A.fan.positive hu
  have hc : Continuous (fun v : Plane => t • v) := by fun_prop
  filter_upwards [hc.continuousAt.eventually hm] with v hv
  intro hv'
  rw [A.local_ray B hu ht,A.local_ray B hv' ht] at hv
  apply le_of_mul_le_mul_left _ hb
  linarith

theorem no_ray_max (hu : rho u = 1) (ht : 0 < t) :
    ¬ IsLocalMax (A.localH B) (t • u) := by
  intro hm
  let b₀ := fun t : ℝ => B.b (t^2)
  have he : deriv b₀ t*(1-A.fan.opening 0 u) = 0 := by
    rcases lt_or_eq_of_le (B.bounds (t^2)).1 with h|h
    · rw [A.local_max_dir B hu ht hm h,sub_self,mul_zero]
    have hh : IsLocalMin b₀ t :=
      Eventually.of_forall (fun y => h.symm.trans_le (B.bounds (y^2)).1)
    rw [hh.deriv_eq_zero,zero_mul]
  have hh := hm.comp_continuous (g:=fun r : ℝ => r • u) (by fun_prop)
  have eq : A.localH B ∘ (fun r => r • u) =ᶠ[𝓝 t] fun r : ℝ =>
      800-r^2-b₀ r*(1-A.fan.opening 0 u) := by
    filter_upwards [eventually_gt_nhds ht] with r hr
    exact A.local_ray B hu hr
  have hb : DifferentiableAt ℝ b₀ t := by
    have hb' : ContDiff ℝ ∞ b₀ := B.smooth.comp (by fun_prop)
    exact hb'.differentiable (by simp) _
  have hd := (hh.congr eq).hasDerivAt_eq_zero ((((hasDerivAt_id' t).pow 2).const_sub 800).sub
    (hb.hasDerivAt.mul_const (1-A.fan.opening 0 u)))
  rw [he] at hd
  norm_num at hd
  linarith

end Tilt

end Sharp
end Grooves
