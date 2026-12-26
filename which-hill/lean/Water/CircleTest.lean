import Water.Tangent

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Calibrate
open Paired Paired.Sard

open Last Thread Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


def spanSq (u : ℝ) := 256 * (Echo.radius u)^2
def mark (u t : ℝ) := 256 * (Echo.radius u * |sin t|)^2
def score (u t : ℝ) :=
  4*u*(Echo.radius u * |cos t| * logSlope (Echo.radius u*|sin t|))

theorem wall_pos (hx : x ∈ window) : 0 < wall x :=
  div_pos (add_pos one_pos (odds_pos x)) (pair_pos hx)

theorem cancel (hx : x ∈ window) : change (1-x)*wall x = 1 := by
  have hp := pair_pos hx
  have ho := odds_pos x
  have he : Echo.pair (1-x) = Echo.pair x := by
    unfold Echo.pair;rw [sub_sub_cancel,add_comm]
  rw [change,he,step_flip,sub_sub_cancel,adjust (small hx),wall]
  field_simp

theorem mark_range (u t : ℝ) : mark u t ∈ Icc 0 (spanSq u) := by
  refine ⟨by unfold mark;positivity,?_⟩
  have hr := (radius_box u).1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right hr (abs_sin_le_one t)) _) (by norm_num)

theorem mark_zero (h : mark u t = 0) : score u t = 0 := by
  have he : Echo.radius u * |sin t| = 0 := by
    unfold mark at h
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))
  rw [score,he,logSlope]
  ring

theorem all_marks (hx : x ∈ Icc 0 (spanSq u)) : ∃ t, mark u t = x := by
  have hc : Continuous (mark u) := by unfold mark;fun_prop
  have h₁ : mark u 0 = 0 := by simp [mark]
  have h₂ : mark u (π/2) = spanSq u := by simp [mark,spanSq]
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (by positivity : 0 ≤ π/2) hc.continuousOn
    (show x ∈ Icc (mark u 0) (mark u (π/2)) by rwa [h₁,h₂])
  exact ⟨t,ht⟩

theorem score_nonnegative (hu : 0 < u) (t : ℝ) : 0 ≤ score u t := by
  have hr := (radius_box u).1
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (logSlope_nn (by positivity)))

theorem score_eq (hx : mark u t ∈ window) :
    (score u t * wall (mark u t))^2 =
      64*u^2*(mark u t)*(spanSq u-mark u t) := by
  have he : score u t * wall (mark u t) =
      (4*u*(Echo.radius u * |cos t| * (512*(Echo.radius u*|sin t|)))) := by
    rw [score,logSlope]
    change (4*u*(Echo.radius u * |cos t| * (512*(Echo.radius u*|sin t|) *
      change (1-mark u t)))) * wall (mark u t) = _
    simp only [mul_assoc,cancel hx,mul_one]
  rw [he]
  have ht : spanSq u - mark u t = 256*(Echo.radius u * |cos t|)^2 := by
    unfold spanSq mark
    rw [mul_pow,mul_pow,sq_abs,sq_abs,← mul_assoc,← mul_assoc]
    linarith [congrArg (fun z => 256*(Echo.radius u)^2*z) (sin_sq_add_cos_sq t)]
  rw [ht,mark]
  ring

theorem score_test (hu : 0 < u) :
    Echo.test u ↔ ∀ t, score u t ≤ 1 := by
  apply forall_congr'
  intro t
  rw [score,le_div_iff₀ (by positivity : 0 < 4*u),mul_comm]

theorem numeric_test (hu : 0 < u) (hb : spanSq u ≤ 1/8) :
    Echo.test u ↔ ∀ x ∈ Ioc 0 (spanSq u), 64*u^2*x*(spanSq u-x) ≤ wall x^2 := by
  rw [score_test hu]
  constructor
  · intro hs x hx
    obtain ⟨t,rfl⟩ := all_marks ⟨hx.1.le,hx.2⟩
    have hm : mark u t ∈ window := ⟨hx.1,hx.2.trans hb⟩
    rw [← score_eq hm]
    exact pow_le_pow_left₀ (mul_nonneg (score_nonnegative hu t) (wall_pos hm).le)
      (mul_le_of_le_one_left (wall_pos hm).le (hs t)) _
  intro hs t
  rcases (mark_range u t).1.eq_or_lt with h|h
  · rw [mark_zero h.symm];exact zero_le_one
  have hm := (mark_range u t).2
  have hw : mark u t ∈ window := ⟨h,hm.trans hb⟩
  have he := hs (mark u t) ⟨h,hm⟩
  rw [← score_eq hw] at he
  have hv := wall_pos hw
  apply le_of_mul_le_mul_right _ hv
  rw [one_mul]
  nlinarith [mul_nonneg (score_nonnegative hu t) hv.le]


theorem affine (hb : 0 < b) (hx : x ∈ Ioc 0 b) {p m : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ p + b*m) (hc : 16*u^2*b^2 ≤ p*(p+b*m)) :
    0 ≤ p + x*m ∧ 64*u^2*x*(b-x) ≤ (p+x*m)^2 := by
  have ha := hx.1.le
  have hv := sub_nonneg.mpr hx.2
  constructor
  · apply nonneg_of_mul_nonneg_left _ hb
    linarith [mul_nonneg hv hp,mul_nonneg ha hq]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  have hg := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*x*(b-x) from
    mul_nonneg (by positivity) hv)
  linarith [sq_nonneg ((b-x)*p-x*(p+b*m))]

theorem lower_certificate {p m : ℝ} (hu : 99 ≤ u) (hb : spanSq u ∈ window) (hr : r ∈ window)
    (hm : m = grad r) (hp : p = wall r - r*m)
    (ha : 0 ≤ p) (hd : 0 ≤ p + spanSq u*m) (hc : 16*u^2*spanSq u^2 ≤ p*(p+spanSq u*m)) :
    u ≤ cutoff := by
  rw [← exact_cutoff,feasibility hu,numeric_test (by linarith) hb.2]
  constructor
  · have hv := hb.2
    unfold spanSq at hv
    nlinarith
  intro x hx
  have he := affine hb.1 hx ha hd hc
  refine he.2.trans (pow_le_pow_left₀ he.1 ?_ 2)
  rw [hp,hm]
  linarith [intercept hr (show x ∈ window from ⟨hx.1,hx.2.trans hb.2⟩)]

theorem upper_certificate (hu : 99 ≤ u) (hb : spanSq u ≤ 1/8) (hx : x ∈ Ioc 0 (spanSq u))
    (hc : wall x^2 < 64*u^2*x*(spanSq u-x)) : cutoff < u := by
  apply lt_of_not_ge
  intro he
  have ht := (feasible_test hu ((exact_cutoff _).mpr he)).2
  exact hc.not_ge ((numeric_test (by linarith) hb).mp ht _ hx)

end Water.Calibrate
