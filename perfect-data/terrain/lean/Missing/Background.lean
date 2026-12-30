import Missing.Terrain

/-! Stationarity on the fixed part. The boundary factors contribute
only slopes of the correct sign. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open Paired.Sard Paired.Layout Metric
variable {E : Set ℝ} {x y u v : ℝ}

theorem path_zero {F : Plane → ℝ} {p : Plane} {c : ℝ → Plane}
    (hf : ContDiff ℝ ∞ F) (hd : fderiv ℝ F p = 0)
    (hc : ContDiff ℝ ∞ c) (he : c u = p) : deriv (F ∘ c) u = 0 := by
  have h := ((hf.differentiable (by simp) (c u)).hasFDerivAt.comp_hasDerivAt u
    (hc.differentiable (by simp) u).hasDerivAt).deriv
  rw [h,he,hd]
  rfl

namespace Plan
variable (P : Plan E)

theorem vertical (hi : (x,y) ∈ Sard.inner) (hd : fderiv ℝ P.fixed (x,y) = 0) :
    y = track x := by
  let c : ℝ → Plane := fun t => (x,t)
  have hz := path_zero P.fixed_smooth hd (show ContDiff ℝ ∞ c by unfold c; fun_prop)
    (show c y = (x,y) from rfl)
  let Z := P.raw (x,y)
  have hφ := (P.Φ_smooth.differentiable (by simp) Z).hasDerivAt
  have hD := (((((hasDerivAt_id' y).sub_const (track x)).const_mul P.D₀).pow 2).const_sub (P.U x))
  have he := ((((taper_smooth.differentiable (by simp) y).hasDerivAt.const_mul
    (taper x)).mul (hφ.comp y hD))).deriv
  have hzero : taper x * deriv taper y * P.Φ Z +
      taper x * taper y * (deriv P.Φ Z *
      -(2*(P.D₀*(y-track x))*(P.D₀*1))) = 0 := by
    have ht := he.symm.trans hz
    simpa only [Function.comp_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat] using ht
  by_contra h
  have ht := tape_sign (track_abs x) y
  have h1 := mul_nonpos_of_nonneg_of_nonpos (mul_pos (tape_pos hi.1) (P.Φ_pos Z)).le ht
  have h2 := mul_pos (mul_pos (mul_pos (tape_pos hi.1) (tape_pos hi.2)) (P.Φ_speed Z))
    (mul_pos (sq_pos_of_pos P.Dpos) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
  change taper x * P.Φ Z * (deriv taper y * (y-track x)) ≤ 0 at h1
  change 0 < taper x * taper y * deriv P.Φ Z * (P.D₀^2*(y-track x)^2) at h2
  linarith only [h1,h2,congrArg (fun t => t*(y-track x)) hzero]

def rail (x : ℝ) := taper x * P.Φ (P.U x)
theorem rail_smooth : ContDiff ℝ ∞ P.rail :=
  taper_smooth.mul (P.Φ_smooth.comp P.U_smooth)

theorem on_track (x : ℝ) : P.fixed (x,track x) = P.rail x := by
  change taper x*taper (track x)*P.Φ (P.U x - (P.D₀*(track x-track x))^2) = _
  rw [taper_full ((track_abs _).trans (by norm_num)),mul_one,sub_self,mul_zero,
    zero_pow (by decide : 2 ≠ 0),sub_zero,rail]

theorem rail_deriv (x : ℝ) : deriv P.rail x =
    deriv taper x * P.Φ (P.U x) + taper x * (deriv P.Φ (P.U x) * deriv P.U x) :=
  ((taper_smooth.differentiable (by simp) x).hasDerivAt.mul
    ((P.Φ_smooth.differentiable (by simp) (P.U x)).hasDerivAt.comp x
      (P.U_smooth.differentiable (by simp) x).hasDerivAt)).deriv

theorem rail_even (x : ℝ) : P.rail (-x) = P.rail x := by
  simp only [rail,taper,U,neg_sq,abs_neg]

theorem rail_only (hx : 0 < x) (hx' : x < 2) (hd : deriv P.rail x = 0) : x = 1 := by
  have h : P.U =ᶠ[𝓝 x] P.side := by
    filter_upwards [le_mem_nhds hx] with t ht
    rw [U,abs_of_nonneg ht]
  rw [P.rail_deriv,h.deriv_eq] at hd
  have ht := tape_pos (x := x) ⟨by linarith,hx'⟩
  rcases lt_trichotomy x 1 with hi|hi|hi
  · rw [(tape_at (show |x| < 8/5 by rw [abs_of_pos hx];linarith)).deriv_eq,
      deriv_const,zero_mul,zero_add] at hd
    exact ((mul_pos ht (mul_pos (P.Φ_speed _) (P.rising ⟨hx,hi⟩))).ne' hd).elim
  · exact hi
  have hn : deriv taper x ≤ 0 := by
    have hb := tape_sign (p := 0) (by norm_num) x
    rw [sub_zero] at hb
    exact nonpos_of_mul_nonpos_left hb hx
  exact ((add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hn (P.Φ_pos _).le)
    (mul_neg_of_pos_of_neg ht (mul_neg_of_pos_of_neg (P.Φ_speed _) (P.falling hi)))).ne hd).elim

theorem fixed_critical {p : Plane} (hi : p ∈ Sard.inner) (hc : p ∉ central)
    (hd : fderiv ℝ P.fixed p = 0) : p = (-1,-1) ∨ p = (1,1) := by
  obtain ⟨x,y⟩ := p
  have he := P.vertical hi hd
  subst y
  have hh : ContDiff ℝ ∞ (fun x => (x,track x)) := contDiff_id.prodMk track_smooth
  have hh' := path_zero P.fixed_smooth hd hh (u := x) rfl
  rw [show P.fixed ∘ (fun x => (x,track x)) = P.rail from funext P.on_track] at hh'
  have hx : x ∈ Ioo (-2:ℝ) 2 := hi.1
  rcases lt_trichotomy x 0 with h|h|h
  · have hd' : deriv P.rail (0-x) = 0 := reflect_critical P.rail_smooth
      (Eventually.of_forall fun y => by rw [zero_sub,P.rail_even]) hh'
    have h' := P.rail_only (by linarith : 0 < 0-x) (by linarith [hx.1]) hd'
    left
    rw [show x = -1 by linarith,track_left]
  · subst x
    rw [track_near (by norm_num)] at hc
    exact (hc (by norm_num [central])).elim
  right
  rw [P.rail_only h hx.2 hh',track_right]

end Plan

end Missing
