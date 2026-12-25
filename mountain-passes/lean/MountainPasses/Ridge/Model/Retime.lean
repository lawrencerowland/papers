import MountainPasses.Ridge.Model.Knots

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {p : Fin n → ℝ}

namespace Knot

variable {v u : Endpt n}

/-- Insert a smooth step in the middle third of each height interval.
The same positive slope remains in a neighbourhood of every knot. -/
def bump (b : Fin n → ℝ) (v : Endpt n) (x : ℝ) :=
  smoothTransition (3 * (x - lower b (prev b v)) / step b b v - 1)

def coeff (b p : Fin n → ℝ) (v : Endpt n) := step b p v - slope b p * step b b v

def liftH (b p : Fin n → ℝ) (x : ℝ) :=
  slope b p * x + ∑ v, coeff b p v * bump b v x

def speed (b p : Fin n → ℝ) := deriv (liftH b p)

theorem bump_sm (b : Fin n → ℝ) (v : Endpt n) : ContDiff ℝ ∞ (bump b v) :=
  smoothTransition.contDiff.comp (g := smoothTransition)
    (f := fun x => 3 * (x - lower b (prev b v)) / step b b v - 1) (by fun_prop)

theorem coeff_sm (b : Fin n → ℝ) (v : Endpt n) : ContDiff ℝ ∞ (fun p => coeff b p v) :=
  (step_sm b v).sub ((slope_sm b).mul contDiff_const)

theorem liftH_sm (b : Fin n → ℝ) : ContDiff ℝ ∞ (Function.uncurry (liftH b)) :=
  ((slope_sm b |>.comp contDiff_fst).mul contDiff_snd).add
    (ContDiff.sum fun v _ => ((coeff_sm b v).comp contDiff_fst).mul
      ((bump_sm b v).comp contDiff_snd))

theorem sm (b p : Fin n → ℝ) : ContDiff ℝ ∞ (liftH b p) :=
  (liftH_sm b).comp (f := fun t : ℝ => (p,t)) (contDiff_const.prodMk contDiff_id)

theorem dh (b p : Fin n → ℝ) (x : ℝ) : HasDerivAt (liftH b p) (speed b p x) x :=
  ((sm b p).differentiable (by simp) x).hasDerivAt

theorem speed_sm (b : Fin n → ℝ) : ContDiff ℝ ∞ (Function.uncurry (speed b)) := by
  let F := Function.uncurry (liftH b)
  have he : Function.uncurry (speed b) =
      fun z => fderiv ℝ F z ((0:Fin n → ℝ),(1:ℝ)) := by
    ext ⟨p,x⟩
    have h := ((liftH_sm b).differentiable (by simp) (p,x)).hasFDerivAt
    exact (h.comp_hasDerivAt x ((hasDerivAt_const x p).prodMk (hasDerivAt_id' x))).deriv
  rw [he]
  exact ((liftH_sm b).fderiv_right (by simp)).clm_apply contDiff_const

theorem speed_cont (b p : Fin n → ℝ) : Continuous (speed b p) :=
  (speed_sm b).continuous.comp (f := fun t : ℝ => (p,t)) (continuous_const.prodMk continuous_id)

variable (hb : Frame b) (hp : p ∈ chamber b)
include hb

theorem before (h : x ≤ lower b (prev b v) + step b b v / 3) : bump b v x = 0 := by
  apply smoothTransition.zero_of_nonpos
  have := (step_bound hb (self hb) v).1
  field_simp
  linarith

theorem after (h : upper b v - step b b v / 3 ≤ x) : bump b v x = 1 := by
  apply smoothTransition.one_of_one_le
  have := (step_bound hb (self hb) v).1
  field_simp
  unfold step at *
  linarith

theorem lower_nn (u : Endpt n) : 0 ≤ lower b u := by
  cases u with
  | none => exact le_rfl
  | some i => exact le_trans (by norm_num) (hb.bounds i).1.le

theorem below (p : Fin n → ℝ) (hx : x ≤ base) : liftH b p x = slope b p*x := by
  unfold liftH
  refine add_eq_left.mpr (Finset.sum_eq_zero fun v _ => ?_)
  rw [before hb,mul_zero]
  unfold step
  unfold base at hx
  linarith [(upper_bounds hb v).1,lower_nn hb (prev b v)]

theorem zero (p : Fin n → ℝ) : liftH b p 0 = 0 := by
  rw [below hb p base_pos.le,mul_zero]

theorem speed_low (p : Fin n → ℝ) (hx : x < base) : speed b p x = slope b p := by
  have he : liftH b p =ᶠ[𝓝 x] fun t => slope b p*t :=
    (eventually_lt_nhds hx).mono fun _ ht => below hb p ht.le
  rw [speed,he.deriv_eq]
  simpa using ((hasDerivAt_id' x).const_mul (slope b p)).deriv

theorem span (p : Fin n → ℝ) (v : Endpt n) :
    liftH b p (upper b v) - liftH b p (lower b (prev b v)) = step b p v := by
  unfold liftH
  rw [add_sub_add_comm,← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · have h := (step_bound hb (self hb) v).1
    rw [after hb (by linarith),before hb (by linarith)]
    unfold coeff step
    ring
  intro u _ hu
  have h := (step_bound hb (self hb) u).1
  have h' := (chosen hb v).1
  rcases lt_or_gt_of_ne ((upper_inj hb).ne hu) with hlt|hlt
  · have := prev_le hb hlt
    rw [after hb (by linarith),after hb (by linarith),sub_self]
  have := prev_le hb hlt
  rw [before hb (by linarith),before hb (by linarith),sub_self]

theorem at_upper (p : Fin n → ℝ) (v : Endpt n) : liftH b p (upper b v) = upper p v := by
  classical
  let s := Finset.univ.filter fun u => liftH b p (upper b u) ≠ upper p u
  by_contra h
  obtain ⟨u,hu,hm⟩ := s.exists_min_image (upper b)
    ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have he : liftH b p (lower b (prev b u)) = lower p (prev b u) := by
    have hi := (chosen hb u).1
    cases hprev : prev b u with
    | none => exact zero hb p
    | some j =>
      rw [hprev] at hi
      by_contra hn
      exact hi.not_ge (hm (some j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  apply (Finset.mem_filter.mp hu).2
  have hh := span hb p u
  unfold step at hh
  linarith

theorem one (p : Fin n → ℝ) : liftH b p 1 = 1 := at_upper hb p none

theorem knot (p : Fin n → ℝ) (j : Fin n) : liftH b p (b j) = p j := at_upper hb p (some j)

theorem affine (p : Fin n → ℝ) (v : Endpt n) :
    ∀ᶠ t in 𝓝 (upper b v), liftH b p t = upper p v + slope b p*(t-upper b v) := by
  have h : ∀ᶠ t in 𝓝 (upper b v), ∀ u, bump b u t = bump b u (upper b v) := by
    refine eventually_all.mpr fun u => ?_
    have h := (step_bound hb (self hb) u).1
    rcases le_or_gt (upper b u) (upper b v) with hl|hl
    · have hi : upper b u - step b b u/3 < upper b v := by linarith
      filter_upwards [eventually_gt_nhds hi] with t ht
      rw [after hb ht.le,after hb hi.le]
    have hi : upper b v < lower b (prev b u) + step b b u/3 := by linarith [prev_le hb hl]
    filter_upwards [eventually_lt_nhds hi] with t ht
    rw [before hb ht.le,before hb hi.le]
  filter_upwards [h] with t ht
  rw [← at_upper hb p v,liftH,liftH]
  simp_rw [ht]
  ring

include hp

theorem coeff_pos (v : Endpt n) : 0 < coeff b p v :=
  sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right (slope_pos hb hp).le
    (step_bound hb (self hb) v).2) (slope_lt hb hp v))

theorem speed_ge (x : ℝ) : slope b p ≤ speed b p x := by
  have hm : Monotone (fun t => liftH b p t - slope b p*t) := by
    intro x y hxy
    simp only [liftH,add_sub_cancel_left]
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (smoothTransition.monotone ?_) (coeff_pos hb hp v).le
    have h := (step_bound hb (self hb) v).1
    gcongr
  have h := hm.deriv_nonneg (x := x)
  change 0 ≤ deriv (liftH b p - fun y => slope b p * y) x at h
  rw [((dh b p x).sub ((hasDerivAt_id' x).const_mul (slope b p))).deriv,mul_one] at h
  exact sub_nonneg.mp h

theorem speed_pos (x : ℝ) : 0 < speed b p x := (slope_pos hb hp).trans_le (speed_ge hb hp x)

theorem strict : StrictMono (liftH b p) :=
  strictMono_of_deriv_pos fun x => speed_pos hb hp x

theorem image (hx : x ≤ 1) : liftH b p '' Icc x 1 = Icc (liftH b p x) 1 := by
  rw [ContinuousOn.image_Icc_of_monotoneOn hx (sm b p).continuous.continuousOn
    ((strict hb hp).monotone.monotoneOn _),one hb]

theorem mem (hx : x ∈ Icc (0:ℝ) 1) : liftH b p x ∈ Icc (0:ℝ) 1 :=
  ⟨(zero hb p).symm.le.trans ((strict hb hp).monotone hx.1),
    ((strict hb hp).monotone hx.2).trans_eq (one hb p)⟩

theorem covers (hy : y ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Icc (0:ℝ) 1, liftH b p x = y := by
  change y ∈ liftH b p '' Icc 0 1
  rwa [image hb hp zero_le_one,zero hb]

theorem subst (hx : x ≤ 1) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Icc x 1, ENNReal.ofReal (speed b p t) * g (liftH b p t)) =
      ∫⁻ t in Icc (liftH b p x) 1, g t := by
  rw [← image hb hp hx,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
    (fun t _ => (dh b p t).hasDerivWithinAt) (strict hb hp).injective.injOn]
  simp_rw [fun t => abs_of_pos (speed_pos hb hp t)]

end Knot
end MountainPasses.Ridge
