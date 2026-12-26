import Water.Paint

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

namespace Board
variable (B : Board) {v w z : ℂ} {x y : ℝ}

theorem land_far (k : Bool) {p : Plane} (h : ∀ v ∈ B.A, ¬B.patch v (xy.symm p)) :
    B.land k p = B.bed p := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using B.land_off k h

theorem start_eq (k : Bool) (h : B.patch 0 (xy.symm (x,y))) :
    B.land k (x,y) = 200+(y-B.b)^2 + B.drop k ((y-B.b)^2+x^2) := by
  have he := B.land_start k h
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  exact he

theorem later_eq (k : Bool) (hv : v ∈ B.cuts) (h : B.patch v (xy.symm (x,y))) :
    B.land k (x,y) = 200+(x-v.re)^2 +
      B.drop (B.colour v == k) ((x-v.re)^2+(y-B.row v)^2) := by
  have he := B.land_later k hv h
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  exact he

theorem land_only (k : Bool) (hi : (x,y) ∈ Paired.Sard.inner)
    (hm : IsLocalMax (B.land k) (x,y)) : (x,y) = (-1,-1) ∨ (x,y) = (1,1) := by
  by_cases hh : ∀ v ∈ B.A, ¬ B.patch v (xy.symm (x,y))
  · apply B.bed_only hi
    exact (show ∀ᶠ p in 𝓝 (x,y), B.land k p ≤ B.land k (x,y) from hm).mono
      fun p hp => ((B.land_above k p).trans hp).trans_eq (B.land_far k hh)
  push Not at hh
  obtain ⟨v,hv,h⟩ := hh
  exfalso
  by_cases h0 : v = 0
  · subst v
    apply no_sq_max B.b (x := y) (f := fun u => B.land k (x,u))
      (hm.comp_continuous (g := fun u => (x,u)) (by fun_prop))
    have hc : Continuous (fun u => ‖xy.symm (x,u)-B.site 0‖) := by fun_prop
    filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (show ‖xy.symm (x,y)-B.site 0‖ < B.r from h))] with u hu
    intro hx
    rw [B.start_eq k h, B.start_eq k (x := x) (y := u) hu]
    exact B.rising k (x^2) hx
  have hj := B.mem_cuts.mpr ⟨h0,hv⟩
  apply no_sq_max v.re (x := x) (f := fun u => B.land k (u,y))
    (hm.comp_continuous (g := fun u => (u,y)) (by fun_prop))
  have hc : Continuous (fun u => ‖xy.symm (u,y)-B.site v‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (show ‖xy.symm (x,y)-B.site v‖ < B.r from h))] with u hu
  intro hx
  rw [B.later_eq k hj h, B.later_eq k hj (x := u) (y := y) hu]
  exact B.rising _ ((y-B.row v)^2) hx

theorem patch_inner (hv : v ∈ B.A) (h : B.patch v z) :
    xy z ∈ Paired.Sard.inner :=
  outer_fits.fits z (by
    change ‖z-hub‖ ≤ 3/20
    linarith [B.patch_close hv h])

theorem land_ok (k : Bool) : Admissible (B.land k) := by
  have eqs (p : Plane) (h : B.bed p = 800) : B.land k p = 800 := by
    have he : ∀ v ∈ B.A, ¬ B.patch v (xy.symm p) := by
      intro v hv hh
      have hl := B.land_low k hv hh
      rw [ContinuousLinearEquiv.apply_symm_apply] at hl
      linarith [B.land_above k p,B.δ_small]
    exact (B.land_far k he).trans h
  refine certify (B.land_smooth k) ?_
    (fun p hi => (B.bed_ok.pos p hi).trans_le (B.land_above k p))
    (eqs _ B.bed_left) (eqs _ B.bed_right) (fun _ _ => B.land_only k)
  intro p hp hi
  refine Eq.trans (B.land_far k ?_) (B.bed_ok.rim p hp hi)
  intro v hv h
  exact hi (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using B.patch_inner hv h)

theorem barrier (k : Bool) (x : ℝ) : B.land k (x,B.b) ≤ 200+B.liftBy k := by
  by_cases h : B.patch 0 (xy.symm (x,B.b))
  · rw [B.start_eq k h,sub_self,zero_pow two_ne_zero,add_zero]
    exact add_le_add le_rfl (B.drop_mem ..).2
  have hn : ∀ v ∈ B.A, ¬B.patch v (xy.symm (x,B.b)) := by
    intro v hv he
    by_cases hv0 : v = 0
    · exact h (hv0 ▸ he)
    exact B.no_cut (by rw [sub_self,abs_zero];linarith [B.pos] : |B.b-B.b| ≤ 2*B.η)
      x v (B.mem_cuts.mpr ⟨hv0,hv⟩) (B.in_pocket he)
  have ht := B.bed_centre (show |B.b-B.b| ≤ B.η/2 by rw [sub_self,abs_zero];linarith [B.pos]) x
  rw [B.land_far k hn,ht, sub_self, zero_pow two_ne_zero,add_zero]
  exact le_trans (mul_le_of_le_one_left (by norm_num : (0:ℝ) ≤ 200)
    (smoothTransition.le_one _)) (le_add_of_nonneg_right (B.lift_mem k).1)

def level (k : Bool) (y : ℝ) := B.R y+B.drop k ((y-B.b)^2)

theorem level_core (k : Bool) (hy : |y-B.b| ≤ B.r) :
    B.level k y = 200+(y-B.b)^2+B.drop k ((y-B.b)^2+0) := by
  unfold r at hy
  rw [level,B.R_core (by linarith [B.pos] : |y-B.b| ≤ B.η),add_zero]

theorem level_far (k : Bool) (hy : B.r ≤ |y-B.b|) : B.level k y = B.R y := by
  rw [level,B.dry k (by nlinarith [B.r_pos,sq_abs (y-B.b)] : B.r^2 ≤ (y-B.b)^2),add_zero]

@[simp] theorem level_b (k : Bool) : B.level k B.b = 200+B.liftBy k := by simp [level]

theorem crest_eq (k : Bool) (y : ℝ) : B.land k (B.route y,y) = B.level k y := by
  by_cases h : |y-B.b| < B.r
  · have hq := (B.crown_zero
      (show |y-B.b| ≤ 1/20 by linarith [B.r_bound])).2
    have hp : B.patch 0 (xy.symm (B.route y,y)) := by
      have he := B.patch_sq 0 (xy.symm (B.route y,y))
      rw [Complex.zero_re,B.row_zero] at he
      change ‖xy.symm (B.route y,y)-B.site 0‖^2 = (B.route y-0)^2+(y-B.b)^2 at he
      rw [hq] at he ⊢
      unfold patch
      nlinarith [sq_abs (y-B.b),B.r_pos,abs_nonneg (y-B.b)]
    rw [B.start_eq k hp,B.level_core k h.le,hq,zero_pow two_ne_zero]
  have hn : ∀ v ∈ B.A, ¬B.patch v (xy.symm (B.route y,y)) := by
    intro v hv he
    have hu := (B.coords he).2
    by_cases hv0 : v = 0
    · rw [hv0,B.row_zero] at hu
      exact h hu
    exact B.path_clear y v (B.mem_cuts.mpr ⟨hv0,hv⟩) (B.in_pocket he)
  rw [B.land_far k hn,B.bed_route y,B.level_far k (not_lt.mp h)]

theorem level_down (k : Bool) : StrictAntiOn (B.level k) (Icc (-1) B.b) := by
  have ha : -1 ≤ B.b-B.r := by linarith [B.b_range.1,B.r_bound]
  have hb : B.b-B.r ≤ B.b := by linarith [B.r_pos]
  rw [← Icc_union_Icc_eq_Icc ha hb]
  refine StrictAntiOn.union ?_ ?_ (isGreatest_Icc ha) (isLeast_Icc hb)
  · intro s hs t ht h
    have far (u : ℝ) (hu : u ∈ Icc (-1) (B.b-B.r)) : B.level k u = B.R u :=
      B.level_far k (by linarith [hu.2,neg_le_abs (u-B.b)])
    rw [far s hs,far t ht]
    exact B.down ⟨hs.1,hs.2.trans hb⟩ ⟨ht.1,ht.2.trans hb⟩ h
  intro s hs t ht h
  have near (u : ℝ) (hu : u ∈ Icc (B.b-B.r) B.b) : |u-B.b| ≤ B.r :=
    abs_le.mpr (by constructor <;> linarith [hu.1,hu.2,B.r_pos])
  rw [B.level_core k (near s hs), B.level_core k (near t ht)]
  exact B.rising k 0 (show (t-B.b)^2 < (s-B.b)^2 by nlinarith [ht.2])

theorem level_up (k : Bool) : StrictMonoOn (B.level k) (Icc B.b 1) := by
  have ha : B.b ≤ B.b+B.r := by linarith [B.r_pos]
  have hb : B.b+B.r ≤ 1 := by linarith [B.r_bound,B.b_eq]
  rw [← Icc_union_Icc_eq_Icc ha hb]
  refine StrictMonoOn.union ?_ ?_ (isGreatest_Icc ha) (isLeast_Icc hb)
  · intro s hs t ht h
    have near (u : ℝ) (hu : u ∈ Icc B.b (B.b+B.r)) : |u-B.b| ≤ B.r :=
      abs_le.mpr (by constructor <;> linarith [hu.1,hu.2,B.r_pos])
    rw [B.level_core k (near s hs), B.level_core k (near t ht)]
    exact B.rising k 0 (show (s-B.b)^2 < (t-B.b)^2 by nlinarith [hs.1])
  intro s hs t ht h
  have far (u : ℝ) (hu : u ∈ Icc (B.b+B.r) 1) : B.level k u = B.R u :=
    B.level_far k (by linarith [hu.1,le_abs_self (u-B.b)])
  rw [far s hs,far t ht]
  exact B.up_to_top ⟨ha.trans hs.1,hs.2⟩ ⟨ha.trans ht.1,ht.2⟩ h

end Board
end Water.Trade
