import Water.Pieces

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff
namespace Water.Precision
open Paired Paired.Sard Paired.Layout
open Spiral Wrap
open Trade

variable (B : Board) (k : Bool) {z v w : ℂ} {p : Plane}

theorem close_x (h : ‖z-B.site v‖ < 2*B.η) : |z.re-v.re| < 2*B.η := by
  simpa using (Complex.abs_re_le_norm (z-B.site v)).trans_lt h
theorem close_y (h : ‖z-B.site v‖ < 2*B.η) : |z.im-B.row v| < 2*B.η := by
  simpa using (Complex.abs_im_le_norm (z-B.site v)).trans_lt h

theorem within (hv : v ∈ B.A) (h : ‖z-B.site v‖ < 2*B.η) :
    |z.re| < 1/50 ∧ |z.im-B.b| < 1/50 := by
  have hh := close_y B h
  rw [Board.row,← sub_sub] at hh
  constructor
  · linarith [abs_sub_abs_le_abs_sub z.re v.re,close_x B h,B.small_re hv,B.cap]
  linarith [abs_sub_abs_le_abs_sub (z.im-B.b) v.im,B.small_im hv,B.cap]

theorem beside (hv : v ∈ B.cuts) (h : ‖z-B.site v‖ < 2*B.η) :
    2*B.η < |z.im-B.b| := by
  obtain ⟨hn,hm⟩ := B.mem_cuts.mp hv
  have hh := close_y B h
  rw [Board.row,← sub_sub] at hh
  linarith [abs_sub_abs_le_abs_sub v.im (z.im-B.b),
    abs_sub_comm v.im (z.im-B.b),(B.axes _ hm hn).2]

theorem locally_unique (hv : v ∈ B.A) (hw : w ∈ B.A)
    (h : ‖z-B.site v‖ < 2*B.η) (he : ‖z-B.site w‖ < 2*B.η) : v = w := by
  by_contra hn
  have hh := norm_sub_le (z-B.site v) (z-B.site w)
  rw [sub_sub_sub_cancel_left,B.site_dist,norm_sub_rev] at hh
  linarith [B.gap v hv w hw hn,B.pos]

theorem single_drop (hv : v ∈ B.A) (h : ‖z-B.site v‖ < 2*B.η) :
    B.land k (xy z) = B.bed (xy z) + B.drop (B.colour v == k) (‖z-B.site v‖^2) := by
  rw [Board.land,Finset.sum_eq_single_of_mem v hv,Board.paint,
    ContinuousLinearEquiv.symm_apply_apply]
  intro w hw he
  exact B.paint_off k (fun hp => he (locally_unique B hw hv
    (show ‖z-B.site w‖ < 2*B.η by unfold Board.patch at hp;linarith [B.r_small,B.pos]) h))

theorem single_cost (hv : v ∈ B.cuts) (h : ‖z-B.site v‖ < 2*B.η) :
    B.cost z.re z.im = B.scoop v z.re z.im := by
  have hm := (B.mem_cuts.mp hv).2
  have he := within B hm h
  rw [Board.cost,(B.crown_zero (he.2.le.trans (by norm_num))).1,zero_mul,zero_add,
    Finset.sum_eq_single_of_mem v hv]
  intro w hw hn
  rw [Board.scoop,B.shade_off (fun hp => hn (locally_unique B (B.mem_cuts.mp hw).2 hm
    (show ‖z-B.site w‖ < 2*B.η from B.pocket_close hp) h)),zero_mul]

theorem pivot_dist (p : Plane) :
    ‖pivotAt B p-B.site 0‖ = ‖xy.symm p-B.site 0‖ := by
  rw [B.site_zero];exact spin_rad B.pivot _ _

theorem pivot_identity (h : B.η ≤ ‖xy.symm p-hub‖) : pivotAt B p = xy.symm p :=
  spin_outer B.pivot _ h

theorem turn_formula (h : ‖xy.symm p-B.site 0‖ < 2*B.η) :
    raw B k p = datum p+B.η^2*through (zoom B.η (B.η,dose k) (xy hub) p) := by
  have hp : ‖pivotAt B p-B.site 0‖ < 2*B.η := (pivot_dist B p).trans_lt h
  have ht := within B B.zero hp
  have hy := close_y B hp
  rw [B.row_zero] at hy
  have hc := (B.crown_zero (ht.2.le.trans (by norm_num))).1
  have hq : |p.1| < 1/50 := (within B B.zero h).1
  have hb : B.bed (xy (pivotAt B p)) = B.shelfBase ((pivotAt B p).im-B.b) := by
    change taper (pivotAt B p).re * (B.R (pivotAt B p).im-B.cost (pivotAt B p).re (pivotAt B p).im) = _
    rw [taper_full (by linarith [ht.1] : |(pivotAt B p).re| ≤ 8/5),
      B.cost_plain (B.no_cut hy.le _),hc,zero_mul,sub_zero,one_mul,
      B.R_inner (ht.2.le.trans (by norm_num))]
  have hs : (B.colour 0 == k) = k := by rw [B.start];cases k <;> rfl
  rw [raw,single_drop B k B.zero hp,hb,pivot_dist,hs,mark_eq,datum,
    taper_full (by linarith : |p.1| ≤ 8/5),Board.shelfBase,scale_im]
  rw [mul_div_cancel_left₀ _ B.pos.ne']
  rw [B.site_zero]
  change 200 + B.η^2 * (B.η * pivotY (scaledCentre B p))^2 +
    B.η^2 * (1-B.η^2) * Trade.ramp (pivotY (scaledCentre B p)^2) +
    B.η^2 * mark (zoom B.η (B.η,dose k) (xy hub) p) = 1*200 + B.η^2 *
    (B.η^2 * (pivotY (scaledCentre B p))^2 + (1-B.η^2)*Trade.ramp (pivotY (scaledCentre B p)^2)
      + mark (zoom B.η (B.η,dose k) (xy hub) p))
  ring

theorem zoom_x (v : ℂ) (a p : Plane) :
    (zoom B.η a (xy (B.site v)) p).2.2.1 = (p.1-v.re)/B.η := by
  simp [zoom,xy,div_eq_mul_inv,mul_comm]
theorem zoom_y (v : ℂ) (a p : Plane) :
    (zoom B.η a (xy (B.site v)) p).2.2.2 = (p.2-B.row v)/B.η := by
  simp [zoom,xy,div_eq_mul_inv,mul_comm]

theorem aux_factor (a b c d e f : ℝ) :
    1 * (200 + a^2*b - c*d*(200+a^2*b-(200+a^2*e^2))) + a^2*f =
    1*200 + a^2*(b-c*d*(b-e^2)+f) := by ring

theorem aux_formula (hv : v ∈ B.cuts) (h : ‖xy.symm p-B.site v‖ < 2*B.η) :
    raw B k p = datum p+B.η^2*auxiliary
      (zoom B.η (B.η,dose (B.colour v == k)) (xy (B.site v)) p) := by
  let a := (B.η,dose (B.colour v == k))
  let Q := zoom B.η a (xy (B.site v)) p
  have ht := within B (B.mem_cuts.mp hv).2 h
  have hx : |p.1| < 1/50 := ht.1
  have hb := beside B hv h
  have hy : 2*B.η ≤ |p.2-B.b| := hb.le
  have hi := pivot_identity B (show B.η ≤ ‖xy.symm p-hub‖ by
    have hl : |(xy.symm p).im-B.b| ≤ ‖xy.symm p-hub‖ := (abs_coordinate _ B.b).2
    linarith [B.pos])
  have he : B.R p.2 = 200+B.η^2*surplus B.η p.2 := by
    rw [B.R_inner (show |p.2-B.b| ≤ 1/20 from ht.2.le.trans (by norm_num)),B.shelf_full hy]
    rfl
  have hs : B.shade v p.1 p.2 = window 1 Q.2.2.1*window 1 Q.2.2.2 := by
    unfold Q
    rw [zoom_x,zoom_y,Board.shade]
    simp only [window,div_one]
  have hu : (p.1-v.re)^2 = B.η^2*Q.2.2.1^2 := by
    unfold Q
    rw [zoom_x,← mul_pow,mul_div_cancel₀ _ B.pos.ne']
  have htar := taper_full (show |p.1| ≤ 8/5 by linarith only [hx])
  have hc : B.cost p.1 p.2 = B.scoop v p.1 p.2 := by
    have H := single_cost B hv h
    rw [show (xy.symm p).re = p.1 by rfl,show (xy.symm p).im = p.2 by rfl] at H
    exact H
  rw [raw,hi,single_drop B k (B.mem_cuts.mp hv).2 h,mark_eq,
    ContinuousLinearEquiv.apply_symm_apply,Board.bed,hc,Board.scoop,hs,he,hu,datum,htar]
  exact aux_factor B.η (surplus B.η p.2) (window 1 Q.2.2.1) (window 1 Q.2.2.2) Q.2.2.1 (mark Q)

end Water.Precision
