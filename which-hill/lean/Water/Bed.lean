import Water.Window

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

namespace Board
variable (B : Board) {v w z : ℂ} {x y : ℝ}

/-! The common base before switching. At every auxiliary site the
deduction makes a hollow with an exact quadratic floor. Outside the sites
it tapers the crest at both summits. -/

def cuts := B.A.erase 0

def scoop (v : ℂ) (x y : ℝ) :=
  B.shade v x y * (B.R y - (200+(x-v.re)^2))

def cost (x y : ℝ) :=
  B.crown y * (x-B.route y)^2 + ∑ v ∈ B.cuts, B.scoop v x y

def bed (p : Plane) := taper p.1 * (B.R p.2 - B.cost p.1 p.2)

@[simp] theorem mem_cuts : v ∈ B.cuts ↔ v ≠ 0 ∧ v ∈ B.A := Finset.mem_erase

theorem cost_smooth : ContDiff ℝ ∞ (fun p : Plane => B.cost p.1 p.2) := by
  unfold cost scoop shade
  apply ContDiff.add
  · fun_prop
  apply ContDiff.sum
  intros;fun_prop

theorem bed_smooth : ContDiff ℝ ∞ B.bed := by
  exact (taper_smooth.comp contDiff_fst).mul ((B.R_smooth.comp contDiff_snd).sub B.cost_smooth)

theorem cost_plain (h : ∀ v ∈ B.cuts, ¬B.pocket v x y) :
    B.cost x y = B.crown y * (x-B.route y)^2 := by
  rw [cost, Finset.sum_eq_zero, add_zero]
  intro v hv
  rw [scoop, B.shade_off (h v hv), zero_mul]

theorem cut_level (hv : v ∈ B.cuts) (h : B.pocket v x y) :
    3*B.η < |y-B.b| ∧ |y-B.b| < 1/50 := by
  obtain ⟨hn,hm⟩ := B.mem_cuts.mp hv
  exact B.pocket_y hm hn h

theorem cut_side (hv : v ∈ B.cuts) (h : B.pocket v x y) :
    3*B.η < |x| ∧ |x| < 1/50 := by
  obtain ⟨hn,hm⟩ := B.mem_cuts.mp hv
  exact B.pocket_x hm hn h

theorem no_cut (h : |y-B.b| ≤ 2*B.η) (x : ℝ) : ∀ v ∈ B.cuts, ¬B.pocket v x y := by
  intro v hv he;linarith [(B.cut_level hv he).1,B.pos]

theorem away (h : 1/50 ≤ |y-B.b|) (x : ℝ) : ∀ v ∈ B.cuts, ¬B.pocket v x y := by
  intro v hv he;linarith [(B.cut_level hv he).2]

theorem path_clear (y : ℝ) : ∀ v ∈ B.cuts, ¬B.pocket v (B.route y) y := by
  intro v hv he
  have ht := (B.cut_side hv he).1
  rw [(B.crown_zero ((B.cut_level hv he).2.le.trans (by norm_num))).2,abs_zero] at ht
  linarith [B.pos]

theorem cost_cut (hv : v ∈ B.cuts) (h : B.pocket v x y) :
    B.cost x y = B.scoop v x y := by
  obtain ⟨hn,hm⟩ := B.mem_cuts.mp hv
  rw [cost, (B.crown_aux hm hn h).1,zero_mul,zero_add,Finset.sum_eq_single_of_mem v hv]
  intro w hw he
  rw [scoop, B.shade_off (fun he' =>
    he (B.pocket_unique (B.mem_cuts.mp hw).2 hm he' h)), zero_mul]

theorem cut_height (hv : v ∈ B.cuts) (h : B.pocket v x y) :
    B.R y = 200+B.η^2*(4-4*B.η^2+(y-B.b)^2) := by
  have hh := B.cut_level hv h
  rw [B.R_inner (by linarith [hh.2] : |y-B.b| ≤ 1/20),
    B.shelf_full (by linarith [B.pos,hh.1] : 2*B.η ≤ |y-B.b|)]

theorem scoop_size (hv : v ∈ B.cuts) (h : B.pocket v x y) :
    0 < B.R y - (200+(x-v.re)^2) := by
  have hq : 1 ≤ 4-4*B.η^2+(y-B.b)^2 := by nlinarith [B.pos,B.cap,sq_nonneg (y-B.b)]
  rw [B.cut_height hv h]
  nlinarith [sq_abs (x-v.re),abs_nonneg (x-v.re),h.1,
    mul_le_mul_of_nonneg_left hq (sq_nonneg B.η)]

theorem cost_nonneg (x y : ℝ) : 0 ≤ B.cost x y := by
  by_cases hh : ∀ v ∈ B.cuts, ¬B.pocket v x y
  · rw [B.cost_plain hh]
    exact mul_nonneg (B.crown_bounds y).1 (sq_nonneg _)
  push Not at hh
  obtain ⟨v,hv,h⟩ := hh
  rw [B.cost_cut hv h,scoop]
  by_cases hj : B.shade v x y = 0
  · rw [hj,zero_mul]
  exact mul_nonneg (B.shade_bounds ..).1
    (B.scoop_size hv h).le

theorem cost_gap (hx : x ∈ strip) (hy : y ∈ Ioo (-2:ℝ) 2) : B.cost x y < B.R y := by
  by_cases hh : ∀ v ∈ B.cuts, ¬B.pocket v x y
  · rw [B.cost_plain hh]
    by_cases hc : B.crown y = 0
    · rw [hc, zero_mul];exact B.R_pos hy
    have hr := B.shelf (B.crown_shelf hc)
    have hu := mul_le_of_le_one_left (sq_nonneg (x-B.route y)) (B.crown_bounds y).2
    have ht := abs_le.mp (B.route_bound y)
    nlinarith [ht.1,ht.2,hx.1,hx.2]
  push Not at hh
  obtain ⟨v,hv,h⟩ := hh
  rw [B.cost_cut hv h,scoop]
  by_cases hj : B.shade v x y = 0
  · rw [hj,zero_mul];exact B.R_pos hy
  have hs := B.scoop_size hv h
  linarith [mul_le_of_le_one_left hs.le (B.shade_bounds v x y).2,sq_nonneg (x-v.re)]

theorem taper_inside (h : x ∈ Ioo (-2:ℝ) 2) : 0 < taper x :=
  smoothTransition.pos_of_pos (by nlinarith [h.1,h.2])

theorem bed_positive (hi : (x,y) ∈ Paired.Sard.inner) : 0 < B.bed (x,y) :=
  mul_pos (taper_inside hi.1)
    (sub_pos.mpr (B.cost_gap (Ioo_subset_Icc_self hi.1) hi.2))

theorem bed_centre (hy : |y-B.b| ≤ B.η/2) (x : ℝ) :
    B.bed (x,y) = taper x * (200+(y-B.b)^2) := by
  simp only [bed,B.cost_plain (B.no_cut (by linarith [B.pos] : |y-B.b| ≤ 2*B.η) x),
    (B.crown_zero (by linarith [B.cap] : |y-B.b| ≤ 1/20)).1,zero_mul,sub_zero,
    B.R_core (by linarith [B.pos] : |y-B.b| ≤ B.η)]

theorem bed_route (y : ℝ) : B.bed (B.route y,y) = B.R y := by
  have ht := taper_full (show |B.route y| ≤ 8/5 by linarith [B.route_bound y])
  simp only [bed,ht,one_mul,B.cost_plain (B.path_clear y),sub_self,zero_pow two_ne_zero,
    mul_zero,sub_zero]

theorem bed_rim (hz : (x,y) ∈ frame) (hi : (x,y) ∉ Paired.Sard.inner) :
    B.bed (x,y) = 0 := by
  rw [← square_eq] at hz
  have hx : x ∈ strip := hz.1
  have hy : y ∈ strip := hz.2
  by_cases he : x ∈ Ioo (-2:ℝ) 2
  · have ht : y = -2 ∨ y = 2 := by
      by_contra! h;exact hi ⟨he,h.1.symm.lt_of_le hy.1,h.2.lt_of_le hy.2⟩
    have hR : B.R y = 0 := by rcases ht with rfl|rfl <;> simp
    have hc : B.crown y = 0 := by
      by_contra hn
      obtain ⟨h1,h2⟩ := B.crown_shelf hn
      rcases ht with rfl|rfl <;> norm_num at *
    have h0 : ∀ v ∈ B.cuts, ¬B.pocket v x y := by
      apply B.away
      rcases ht with rfl|rfl <;> norm_num [B.b_eq]
    simp [bed,B.cost_plain h0,hR,hc]
  have hx4 : x^2 = 4 := by
    rcases hx.1.eq_or_lt with h|h
    · rw [← h];norm_num
    rcases hx.2.eq_or_lt with h'|h'
    · rw [h'];norm_num
    exact (he ⟨h,h'⟩).elim
  have ht : taper x = 0 := smoothTransition.zero_of_nonpos (by rw [hx4];norm_num)
  simp [bed,ht]

theorem bed_start (h : B.patch 0 z) :
    B.bed (xy z) = 200 + (z.im-B.b)^2 := by
  obtain ⟨hx,hy⟩ := B.coords h
  rw [Complex.zero_re,sub_zero] at hx
  rw [row_zero] at hy
  have ht : |z.im-B.b| ≤ B.η/2 := by unfold r at hy;linarith [B.pos]
  change B.bed (z.re,z.im) = _
  rw [B.bed_centre ht,taper_full (by linarith [B.r_bound] : |z.re| ≤ 8/5),one_mul]

theorem bed_later (hv : v ∈ B.cuts) (h : B.patch v z) :
    B.bed (xy z) = 200 + (z.re-v.re)^2 := by
  obtain ⟨hx,hy⟩ := B.coords h
  have hh := (B.cut_side hv (B.in_pocket h)).2
  have ht : |z.im-B.row v| ≤ B.η/2 := by unfold r at hy;linarith [B.pos]
  change taper z.re * (B.R z.im - B.cost z.re z.im) = _
  rw [B.cost_cut hv (B.in_pocket h),scoop,
    B.shade_full (by unfold r at hx;linarith [B.pos] : |z.re-v.re| ≤ B.η/2) ht,
    taper_full (by linarith : |z.re| ≤ 8/5),one_mul,one_mul,sub_sub_cancel]

theorem bed_rail (hy : y ∈ Icc (19/20:ℝ) 1) : 400 ≤ B.bed (0,y) := by
  have hh := B.away (show 1/50 ≤ |y-B.b| by linarith [le_abs_self (y-B.b),hy.1,B.b_eq]) 0
  change 400 ≤ taper 0 * (B.R y-B.cost 0 y)
  rw [B.cost_plain hh,taper_full (by norm_num : |(0:ℝ)| ≤ 8/5),one_mul,zero_sub,neg_sq]
  have ht := mul_le_of_le_one_left (sq_nonneg (B.route y)) (B.crown_bounds y).2
  nlinarith [B.high hy,B.route_bound y,sq_abs (B.route y),abs_nonneg (B.route y)]

end Board
end Water.Trade
