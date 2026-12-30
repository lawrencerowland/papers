import Missing.Station

/-! Two area coordinates. The variable terms in the charts are cut off
before the unchanged background is restored. The bound for the transverse
derivative uses only profile values, never their slopes. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open Paired.Sard

variable {E : Set ℝ} {x y u v t : ℝ}

namespace Plan
variable (P : Plan E)

def A₀ := 1000*P.L
def D₀ := 1000*P.A₀
def B₀ := 2*P.D₀^2

theorem big : 1000 ≤ P.A₀ := by unfold A₀; linarith [P.large]
theorem wide : 1000000 ≤ P.D₀ := by unfold D₀; linarith [P.big]
theorem tall : 2 ≤ P.B₀ := by unfold B₀; nlinarith [P.wide]
theorem Dpos : 0 < P.D₀ := lt_of_lt_of_le (by norm_num) P.wide
theorem Apos : 0 < P.A₀ := lt_of_lt_of_le (by norm_num) P.big

def χ (t : ℝ) := 1-ramp 1 (1+P.A₀) t
def ρ (t : ℝ) := ramp (1+P.A₀) (1+2*P.A₀) t

theorem χ_smooth : ContDiff ℝ ∞ P.χ := contDiff_const.sub (ramp_smooth _ _)
theorem ρ_smooth : ContDiff ℝ ∞ P.ρ := ramp_smooth _ _

theorem χ_one (h : t ≤ 1) : P.χ t = 1 := by
  rw [χ,before (by linarith [P.big]) h,sub_zero]
theorem χ_zero (h : 1+P.A₀ ≤ t) : P.χ t = 0 := by
  rw [χ,after (by linarith [P.big]) h,sub_self]
theorem ρ_zero (h : t ≤ 1+P.A₀) : P.ρ t = 0 := before (by linarith [P.big]) h
theorem ρ_one (h : 1+2*P.A₀ ≤ t) : P.ρ t = 1 := after (by linarith [P.big]) h

theorem short_ramp {a b : ℝ} (h : b-a = P.A₀) (t : ℝ) :
    |deriv (ramp a b) t| ≤ 1/1000 := by
  have hp := P.Apos
  rw [ramp_speed,h,mul_one_div,abs_div,abs_of_pos hp,
    abs_of_nonneg smoothTransition.monotone.deriv_nonneg,div_le_iff₀ hp]
  exact (P.ds _).trans (by unfold A₀; linarith)

theorem χ_bound (t : ℝ) : |deriv P.χ t| ≤ 1/1000 := by
  unfold χ
  rw [deriv_const_sub,abs_neg]
  exact P.short_ramp (by ring) t

theorem ρ_bound (t : ℝ) : |deriv P.ρ t| ≤ 1/1000 := P.short_ramp (by ring) t

end Plan

def mask (v : ℝ) := smoothTransition (9-v^2)
theorem mask_smooth : ContDiff ℝ ∞ mask := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold mask
  fun_prop
theorem mask_one (h : |v| ≤ 2) : mask v = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs v,abs_nonneg v])
theorem mask_zero (h : 3 ≤ |v|) : mask v = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs v])

structure Patch where
  H : ℝ → ℝ
  G : ℝ → ℝ
  sh : ContDiff ℝ ∞ H
  sg : ContDiff ℝ ∞ G
  off : ∀ v, 2 < |v| → G v = H v
  small : ∀ v, |v| ≤ 3 → |H v| ≤ 9 ∧ |G v| ≤ 9

def Cut.firstPatch {P : Plan E} (W : Cut P) : Patch where
  H v := -v^2
  G := W.R
  sh := by fun_prop
  sg := W.R_smooth
  off := fun _ hv => W.R_far (by linarith)
  small := by
    intro v hv
    have hh : |-v^2| ≤ 9 := by
      rw [abs_neg,abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs v,abs_nonneg v]
    refine ⟨hh,?_⟩
    rcases le_or_gt 1 |v| with h|h
    · rwa [W.R_far h]
    have hr := W.R_bounds (abs_le.mp h.le)
    exact abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2,W.zle]⟩

def Cut.secondPatch {P : Plan E} (W : Cut P) : Patch where
  H := id
  G := W.T
  sh := contDiff_id
  sg := W.T_smooth
  off := by
    intro v hv
    rcases lt_abs.mp hv with h|h
    · exact W.T_after h.le
    exact W.T_before (by linarith)
  small := by
    intro v hv
    have hh : |v| ≤ 9 := by linarith
    refine ⟨hh,?_⟩
    rcases le_or_gt v (-1) with h|h
    · rwa [W.T_before h]
    rcases le_or_gt 2 v with h'|h'
    · rwa [W.T_after h']
    have ht := W.T_bounds ⟨h.le,h'.le⟩
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩

namespace Patch
variable (J : Patch) (P : Plan E)

def excess (t v : ℝ) :=
  mask v * ((P.ρ t-1)*J.H v + P.χ t*J.G v)
def height (u v : ℝ) := u^2 + J.H v + J.excess P (u^2) v
def line (v t : ℝ) := t + J.H v + J.excess P t v

theorem excess_smooth : ContDiff ℝ ∞ (fun p : Plane => J.excess P p.1 p.2) := by
  have hχ := P.χ_smooth
  have hρ := P.ρ_smooth
  have hη := mask_smooth
  have hf := J.sh
  have hg := J.sg
  unfold excess
  fun_prop

theorem excess_zero (h : 1+2*P.A₀ ≤ t ∨ 3 ≤ |v|) : J.excess P t v = 0 := by
  rcases h with h|h
  · rw [excess,P.ρ_one h,P.χ_zero (by linarith [P.big])]
    ring
  rw [excess,mask_zero h,zero_mul]

theorem core (hu : u^2 ≤ 1) (v : ℝ) : J.height P u v = u^2 + J.G v := by
  rw [height,excess,P.χ_one hu,P.ρ_zero (hu.trans (by linarith [P.big]))]
  rcases le_or_gt |v| 2 with h|h
  · rw [mask_one h]; ring
  rw [J.off v h]; ring

theorem active (hu : u^2 ≤ 1+P.A₀) (hv : |v| ≤ 2) :
    J.height P u v = u^2 + P.χ (u^2) * J.G v := by
  rw [height,excess,P.ρ_zero hu,mask_one hv]
  ring

theorem line_smooth (v : ℝ) : ContDiff ℝ ∞ (J.line P v) :=
  (contDiff_id.add contDiff_const).add (J.excess_smooth P |>.comp
    (contDiff_id.prodMk contDiff_const))

theorem line_speed (v t : ℝ) : 0 < deriv (J.line P v) t := by
  have hr := (P.ρ_smooth.differentiable (by simp) t).hasDerivAt
  have hc := (P.χ_smooth.differentiable (by simp) t).hasDerivAt
  have hd := ((hasDerivAt_id' t).add_const (J.H v)).add
    ((((hr.sub_const 1).mul_const (J.H v)).add (hc.mul_const (J.G v))).const_mul (mask v))
  rw [show deriv (J.line P v) t = _ from hd.deriv]
  rcases le_or_gt 3 |v| with h|h
  · rw [mask_zero h]; norm_num
  obtain ⟨hh,hg⟩ := J.small v h.le
  have hm : |mask v| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ mask v from smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  have hl : |mask v * (deriv P.ρ t * J.H v + deriv P.χ t * J.G v)| ≤
      1*(1/1000*9+1/1000*9) := by
    rw [abs_mul]
    refine mul_le_mul hm ?_ (abs_nonneg _) zero_le_one
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (P.ρ_bound t) hh (abs_nonneg _) (by norm_num))
      (mul_le_mul (P.χ_bound t) hg (abs_nonneg _) (by norm_num))
  linarith [(abs_le.mp hl).1]

theorem low (u v : ℝ) : J.G v ≤ J.height P u v := by
  have hm := (strictMono_of_deriv_pos (J.line_speed P v)).monotone (sq_nonneg u)
  have he : J.line P v 0 = J.G v := by
    change J.line P v 0 = _
    simpa [height,line] using J.core P (u := 0) (by norm_num) v
  exact he.symm.trans_le hm

end Patch

end Missing
