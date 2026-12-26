import Water.Bed

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

/-! Exclusion of unintended summits. -/

theorem no_sq_max {x : ℝ} (c : ℝ) {f : ℝ → ℝ} (hm : IsLocalMax f x)
    (h : ∀ᶠ u in 𝓝 x, (x-c)^2 < (u-c)^2 → f x < f u) : False := by
  have ht : ∀ᶠ u in 𝓝 x, (u-c)^2 ≤ (x-c)^2 :=
    h.and (show ∀ᶠ u in 𝓝 x, f u ≤ f x from hm) |>.mono fun _ hu =>
      not_lt.mp (fun hl => (hu.1 hl).not_ge hu.2)
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp ht
  have ha := hu (show x+r/2 ∈ Metric.ball x r by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith)
  have hb := hu (show x-r/2 ∈ Metric.ball x r by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith)
  change (x+r/2-c)^2 ≤ (x-c)^2 at ha
  change (x-r/2-c)^2 ≤ (x-c)^2 at hb
  nlinarith

theorem certify {f : Plane → ℝ} (smooth : ContDiff ℝ ∞ f)
    (rim : ∀ p ∈ frame, p ∉ Paired.Sard.inner → f p = 0)
    (pos : ∀ p ∈ Paired.Sard.inner, 0 < f p)
    (left : f (-1,-1) = 800) (right : f (1,1) = 800)
    (only : ∀ x y, (x,y) ∈ Paired.Sard.inner → IsLocalMax f (x,y) →
      (x,y) = (-1,-1) ∨ (x,y) = (1,1)) : Admissible f := by
  have he (p : Plane) (hp : p ∈ frame) (hm : IsLocalMaxOn f frame p) :
      p = (-1,-1) ∨ p = (1,1) := by
    obtain ⟨x,y⟩ := p
    have hi : (x,y) ∈ Paired.Sard.inner := by
      have hx : x ∈ strip := ⟨hp.1.1,hp.2.1⟩
      have hy : y ∈ strip := ⟨hp.1.2,hp.2.2⟩
      have hmove {u t : ℝ} (hu : u ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
          (1-t)*u ∈ Ioo (-2:ℝ) 2 := by
        constructor <;> linarith [mul_le_mul_of_nonneg_left hu.1 (sub_nonneg.mpr ht.2.le),
          mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr ht.2.le),ht.1]
      by_contra hn
      obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
        (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove hx hu,hmove hy hu⟩)
      rw [rim _ hp hn] at hb
      exact (pos _ ⟨hmove hx ht,hmove hy ht⟩).not_ge hb
    exact only x y hi (hm.isLocalMax (mem_of_superset (inner_open.mem_nhds hi) inner_sub))
  have height (p : Plane) (h : p = (-1,-1) ∨ p = (1,1)) : f p = 800 :=
    h.elim (fun e => e.symm ▸ left) (fun e => e.symm ▸ right)
  obtain ⟨w,hw,hmax⟩ := frame_compact.exists_isMaxOn
    ⟨(0,0),by norm_num [frame,Prod.le_def]⟩ smooth.continuous.continuousOn
  have hah := height w (he w hw (show ∀ᶠ t in 𝓝[frame] w, f t ≤ f w from
    eventually_mem_set.mpr self_mem_nhdsWithin |>.mono fun _ ht => hmax ht))
  refine ⟨smooth,rim,pos,left,right,fun p hp => ⟨he p hp,fun h => ?_⟩⟩
  exact (show ∀ᶠ t in 𝓝[frame] p, f t ≤ f p from
    eventually_mem_set.mpr self_mem_nhdsWithin |>.mono fun _ ht =>
      (hmax ht).trans_eq (hah.trans (height p h).symm))

namespace Board

variable (B : Board) {x y : ℝ} {v : ℂ}

theorem bed_no_cut_max (hv : v ∈ B.cuts) (h : B.pocket v x y)
    (hh : B.shade v x y ≠ 0) (hm : IsLocalMax B.bed (x,y)) : False := by
  have hx := h.1
  have hxt := taper_full (show |x| ≤ 8/5 by linarith [(B.cut_side hv h).2])
  have hp := lt_of_le_of_ne (B.shade_bounds v x y).1 hh.symm
  apply no_sq_max (x := x) v.re (f := fun t => B.bed (t,y))
    (hm.comp_continuous (g := fun t => (t,y)) (by fun_prop))
  filter_upwards [(show Continuous (fun u => |u-v.re|) by fun_prop).continuousAt
    |>.eventually (gt_mem_nhds hx)] with u hu
  intro hsq
  have hu' : B.pocket v u y := ⟨hu,h.2⟩
  have hv' := taper_full (show |u| ≤ 8/5 by linarith [(B.cut_side hv hu').2])
  change taper x * (B.R y - B.cost x y) < taper u * (B.R y - B.cost u y)
  rw [hxt,hv',one_mul,one_mul,B.cost_cut hv h,B.cost_cut hv hu',scoop,scoop]
  apply sub_lt_sub_left
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (B.shade_anti v y hsq.le)
    (B.scoop_size hv hu').le) (mul_lt_mul_of_pos_left (by linarith) hp)

theorem bed_no_crown_max (hi : (x,y) ∈ Paired.Sard.inner)
    (hh : ∀ v ∈ B.cuts, ¬B.pocket v x y) (hc : B.cost x y ≠ 0)
    (hm : IsLocalMax B.bed (x,y)) : False := by
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  have hp : B.route y ∈ strip := by
    have hb := abs_le.mp (B.route_bound y)
    constructor <;> linarith [hb.1,hb.2]
  obtain ⟨t,ht,hle⟩ := nearby (hm.on (s := frame)) (fun t => ((1-t)*x+t*B.route y,y))
    (by fun_prop) (by simp) (fun _ hu => by
      rw [← square_eq];exact ⟨blend_mem hx hp hu,Ioo_subset_Icc_self hi.2⟩)
  let u := (1-t)*x+t*B.route y
  have hu : u ∈ strip := blend_mem hx hp ht
  have ha' : 1/50 ≤ |y-B.b| := by
    by_contra! he
    exact hc (by rw [B.cost_plain hh,(B.crown_zero (he.le.trans (by norm_num))).1,zero_mul])
  have ha : B.cost u y = (1-t)^2 * B.cost x y := by
    rw [B.cost_plain (B.away ha' u), B.cost_plain hh]
    unfold u;ring
  have hv : B.cost u y < B.cost x y := ha.trans_lt
    (mul_lt_of_lt_one_left (lt_of_le_of_ne (B.cost_nonneg x y) hc.symm)
      (by nlinarith [ht.1,ht.2]))
  apply (show B.bed (x,y) < B.bed (u,y) from ?_).not_ge hle
  exact lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hv _) (taper_inside hi.1))
    (mul_le_mul_of_nonneg_right (taper_towards x (B.route_bound y) ht)
      (sub_pos.mpr (B.cost_gap hu hi.2)).le)

theorem bed_max_free (hi : (x,y) ∈ Paired.Sard.inner)
    (hm : IsLocalMax B.bed (x,y)) : B.cost x y = 0 := by
  by_contra he
  by_cases hh : ∀ v ∈ B.cuts, ¬B.pocket v x y
  · exact B.bed_no_crown_max hi hh he hm
  push Not at hh
  obtain ⟨v,hv,h⟩ := hh
  exact B.bed_no_cut_max hv h (fun eh => he (by rw [B.cost_cut hv h,scoop,eh,zero_mul])) hm

theorem bed_only (hi : (x,y) ∈ Paired.Sard.inner) (hm : IsLocalMax B.bed (x,y)) :
    (x,y) = (-1,-1) ∨ (x,y) = (1,1) := by
  have hf := B.bed_max_free hi hm
  have ht : IsLocalMax (fun t => B.bed (x,t)) y :=
    hm.comp_continuous (g := fun t => (x,t)) (by fun_prop)
  have hd : HasDerivAt (B.cost x) 0 y := by
    have hl : IsLocalMin (B.cost x) y := show ∀ᶠ t in 𝓝 y, B.cost x y ≤ B.cost x t from
      Eventually.of_forall (fun t => hf.trans_le (B.cost_nonneg x t))
    have hD : ContDiff ℝ ∞ (B.cost x) :=
      B.cost_smooth.comp (g := fun p : Plane => B.cost p.1 p.2)
        (f := fun t => (x,t)) (by fun_prop)
    rw [← hl.deriv_eq_zero]
    exact (hD.differentiable (by simp) _).hasDerivAt
  have he := (((B.R_smooth.differentiable (by simp) y).hasDerivAt.sub hd).const_mul
    (taper x)).deriv
  rw [show (fun t => taper x * (B.R - B.cost x) t) = (fun t => B.bed (x,t)) by rfl,
    ht.deriv_eq_zero,sub_zero] at he
  have h0 := (mul_eq_zero.mp he.symm).resolve_left (taper_inside hi.1).ne'
  rcases B.R_crit (y := y) hi.2 h0 with rfl|rfl|h
  · rw [B.cost_plain (B.away (by norm_num [B.b_eq]) x),B.crown_near.1,B.crown_near.2,
      one_mul] at hf
    have hx := sub_eq_zero.mp (sq_eq_zero_iff.mp hf)
    exact Or.inl (by rw [hx])
  · rw [B.cost_plain (B.away (by norm_num [B.b_eq]) x),B.crown_far.1,B.crown_far.2,
      one_mul] at hf
    have hx := sub_eq_zero.mp (sq_eq_zero_iff.mp hf)
    exact Or.inr (by rw [hx])
  subst y
  exfalso
  apply no_sq_max B.b ht
  have hj : |B.b - B.b| < B.η/2 := by rw [sub_self,abs_zero];linarith [B.pos]
  filter_upwards [(show Continuous (fun t => |t-B.b|) by fun_prop).continuousAt
    |>.eventually (gt_mem_nhds hj)] with u hu
  intro hsq
  rw [B.bed_centre hj.le,B.bed_centre hu.le]
  exact mul_lt_mul_of_pos_left (by linarith) (taper_inside hi.1)

theorem bed_left : B.bed (-1,-1) = 800 := by
  simpa only [B.crown_near.2,B.R_minus] using B.bed_route (-1)

theorem bed_right : B.bed (1,1) = 800 := by
  simpa only [B.crown_far.2,B.R_plus] using B.bed_route 1

theorem bed_ok : Admissible B.bed :=
  certify B.bed_smooth (fun _ => B.bed_rim) (fun _ => B.bed_positive) B.bed_left B.bed_right
    (fun _ _ => B.bed_only)

end Board
end Water.Trade
