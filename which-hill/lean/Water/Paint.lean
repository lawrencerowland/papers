import Water.Out

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

/-! Identical radial additions, small enough for the quadratic floor
to keep rising transversely. -/

def speedLimit := (step_bound 1).choose
theorem speedLimit_nonneg : 0 ≤ speedLimit := (step_bound 1).choose_spec.1
theorem speedLimit_bound (x : ℝ) : deriv smoothTransition x ≤ speedLimit := by
  have h : ‖iteratedDeriv 1 smoothTransition x‖ ≤ speedLimit := (step_bound 1).choose_spec.2 x
  rw [iteratedDeriv_one,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

namespace Board
variable (B : Board) {v w z : ℂ} {x y : ℝ}

def δ := B.r^2 / (speedLimit + 1)
def liftBy (k : Bool) := if k then B.δ else 0
def drop (k : Bool) (u : ℝ) := B.liftBy k * smoothTransition (1-u/B.r^2)

theorem δ_pos : 0 < B.δ := by
  have h := speedLimit_nonneg
  have hr := B.r_pos
  unfold δ;positivity

theorem δ_small : B.δ < 1 := by
  have h := speedLimit_nonneg
  unfold δ
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [B.r_bound,B.r_pos]

@[simp] theorem lift_true : B.liftBy true = B.δ := rfl
@[simp] theorem lift_false : B.liftBy false = 0 := rfl
@[simp] theorem drop_zero (k : Bool) : B.drop k 0 = B.liftBy k := by simp [drop]
@[simp] theorem drop_false (u : ℝ) : B.drop false u = 0 := by simp [drop]

theorem lift_mem (k : Bool) : B.liftBy k ∈ Icc (0:ℝ) B.δ := by
  cases k
  · exact ⟨le_rfl,B.δ_pos.le⟩
  exact ⟨B.δ_pos.le,le_rfl⟩

theorem drop_mem (k : Bool) (u : ℝ) : B.drop k u ∈ Icc (0:ℝ) (B.liftBy k) :=
  ⟨mul_nonneg (B.lift_mem k).1 (smoothTransition.nonneg _),
    mul_le_of_le_one_right (B.lift_mem k).1 (smoothTransition.le_one _)⟩

theorem dry (k : Bool) (h : B.r^2 ≤ x) : B.drop k x = 0 := by
  rw [drop,smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((one_le_div (pow_pos B.r_pos 2)).mpr h)),mul_zero]

theorem drop_smooth (k : Bool) : ContDiff ℝ ∞ (B.drop k) := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hr := B.r_pos
  unfold drop;fun_prop (disch := positivity)

theorem rising (k : Bool) (c : ℝ) :
    StrictMono (fun u : ℝ => 200+u+B.drop k (u+c)) := by
  apply strictMono_of_deriv_pos
  intro u
  let g := fun t : ℝ => 1-(t+c)/B.r^2
  have hg : HasDerivAt g (-(1/B.r^2)) u :=
    (((hasDerivAt_id' u).add_const c).div_const _).const_sub 1
  have ht := ((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).differentiable
      (by simp) (g u)).hasDerivAt.comp u hg
  have he := ((hasDerivAt_id' u).const_add 200).add (ht.const_mul (B.liftBy k))
  have he' : deriv (fun t : ℝ => 200+t+B.drop k (t+c)) u =
      1+B.liftBy k * (deriv smoothTransition (g u) * -(1/B.r^2)) := he.deriv
  rw [he']
  have ha : B.liftBy k * deriv smoothTransition (g u) < B.r^2 := by
    apply lt_of_le_of_lt (mul_le_mul (B.lift_mem k).2 (speedLimit_bound (g u))
      smoothTransition.monotone.deriv_nonneg B.δ_pos.le)
    unfold δ
    have hh := speedLimit_nonneg
    have hh' := B.r_pos
    field_simp
    linarith
  have hp := pow_pos B.r_pos 2
  convert sub_pos.mpr ((div_lt_one hp).mpr ha) using 1
  ring

theorem patch_sq (v z : ℂ) :
    ‖z-B.site v‖^2 = (z.re-v.re)^2+(z.im-B.row v)^2 := by
  rw [Complex.sq_norm];simp [Complex.normSq_apply,pow_two]

def paint (k : Bool) (v : ℂ) (p : Plane) :=
  B.drop (B.colour v == k) (‖xy.symm p-B.site v‖^2)

def land (k : Bool) (p : Plane) := B.bed p + ∑ v ∈ B.A, B.paint k v p

theorem paint_smooth (k : Bool) (v : ℂ) : ContDiff ℝ ∞ (B.paint k v) := by
  have he : B.paint k v =
      fun p : Plane => B.drop (B.colour v == k) ((p.1-v.re)^2+(p.2-B.row v)^2) := by
    funext p
    rw [paint,B.patch_sq]
    rfl
  rw [he]
  exact (B.drop_smooth _).comp (f := fun p : Plane => (p.1-v.re)^2+(p.2-B.row v)^2)
    (by fun_prop)

theorem land_smooth (k : Bool) : ContDiff ℝ ∞ (B.land k) := by
  unfold land
  exact B.bed_smooth.add (ContDiff.sum (fun _ _ => B.paint_smooth k _))

theorem land_above (k : Bool) (p : Plane) : B.bed p ≤ B.land k p :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (B.drop_mem _ _).1)

theorem paint_off (k : Bool) (h : ¬B.patch v z) : B.paint k v (xy z) = 0 := by
  rw [paint,ContinuousLinearEquiv.symm_apply_apply]
  exact B.dry _ (pow_le_pow_left₀ B.r_pos.le (not_lt.mp h) _)

theorem land_off (k : Bool) (h : ∀ v ∈ B.A, ¬B.patch v z) :
    B.land k (xy z) = B.bed (xy z) := by
  rw [land,Finset.sum_eq_zero (fun v hv => B.paint_off k (h v hv)),add_zero]

theorem land_patch (k : Bool) (hv : v ∈ B.A) (h : B.patch v z) :
    B.land k (xy z) = B.bed (xy z) + B.drop (B.colour v == k) (‖z-B.site v‖^2) := by
  rw [land,Finset.sum_eq_single_of_mem v hv,paint,ContinuousLinearEquiv.symm_apply_apply]
  exact fun w hw he => B.paint_off k fun hw' => he (B.patch_unique hw hv hw' h)

theorem land_start (k : Bool) (h : B.patch 0 z) :
    B.land k (xy z) = 200+(z.im-B.b)^2 +
      B.drop k ((z.im-B.b)^2+z.re^2) := by
  rw [B.land_patch k B.zero h,B.bed_start h,B.patch_sq,B.start,B.row_zero,
    Complex.zero_re,sub_zero,add_comm (z.re^2)]
  cases k <;> rfl

theorem land_later (k : Bool) (hv : v ∈ B.cuts) (h : B.patch v z) :
    B.land k (xy z) = 200+(z.re-v.re)^2 +
      B.drop (B.colour v == k) ((z.re-v.re)^2+(z.im-B.row v)^2) := by
  rw [B.land_patch k (B.mem_cuts.mp hv).2 h,B.bed_later hv h,B.patch_sq]

theorem land_low (k : Bool) (hv : v ∈ B.A) (h : B.patch v z) :
    B.land k (xy z) ≤ 201+B.δ := by
  rw [B.land_patch k hv h]
  have hp := (B.drop_mem (B.colour v == k) (‖z-B.site v‖^2)).2.trans (B.lift_mem _).2
  apply add_le_add _ hp
  obtain ⟨hx,hy⟩ := B.coords h
  by_cases h0 : v = 0
  · subst v
    rw [B.bed_start h]
    rw [B.row_zero] at hy
    nlinarith [sq_abs (z.im-B.b),abs_nonneg (z.im-B.b),B.r_bound]
  rw [B.bed_later (B.mem_cuts.mpr ⟨h0,hv⟩) h]
  nlinarith [sq_abs (z.re-v.re),abs_nonneg (z.re-v.re),B.r_bound]

end Board
end Water.Trade
