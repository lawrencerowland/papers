import Water.Dial

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Calibrate
open Paired Paired.Sard

open Last Thread Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! A certificate for the numerical value of the first transition.
Set x = 256 (a sin t)², b = 256 a². The score test becomes
8 u √(x (b-x)) ≤ wall x. For small b the right hand side is convex.
One tangent therefore certifies every phase at once. -/

def odds (x : ℝ) := exp (x⁻¹-(1-x)⁻¹)
def speed (x : ℝ) := 2*(1-x)⁻¹^3-2*x⁻¹^3
def accel (x : ℝ) := 6*(1-x)⁻¹^4+6*x⁻¹^4
def wall (x : ℝ) := (1+odds x) / Echo.pair x
def grad (x : ℝ) := -odds x - (1+odds x)*speed x / Echo.pair x^2
def bend (x : ℝ) :=
  odds x * Echo.pair x + odds x * (speed x/Echo.pair x) -
    (1+odds x)*(accel x/Echo.pair x^2) +
    2*(1+odds x)*(speed x)^2 / Echo.pair x^3

abbrev window := Ioc (0:ℝ) (1/8)

theorem small (hx : x ∈ window) : x ∈ Ioo (0:ℝ) 1 :=
  ⟨hx.1,by linarith [hx.2]⟩

theorem pair_pos (hx : x ∈ window) : 0 < Echo.pair x := by
  have hp := hx.1
  unfold Echo.pair
  positivity

theorem odds_pos (x : ℝ) : 0 < odds x := exp_pos _

theorem adjust (hx : x ∈ Ioo (0:ℝ) 1) : S x = 1/(1+odds x) := by
  have hp := hx.1
  have hq := sub_pos.mpr hx.2
  simp only [smoothTransition,expNegInvGlue,if_neg hp.not_ge,if_neg hq.not_ge,odds]
  rw [div_eq_div_iff (by positivity) (by positivity),mul_add,one_mul,mul_one,
    ← exp_add,show -x⁻¹+(x⁻¹-(1-x)⁻¹) = -(1-x)⁻¹ by ring]

theorem d_odds (hx : x ∈ window) :
    HasDerivAt odds (-(odds x)*Echo.pair x) x := by
  have h₁ := (hasDerivAt_id' x).fun_inv hx.1.ne'
  have h₂ := ((hasDerivAt_id' x).const_sub 1).fun_inv (sub_pos.mpr (small hx).2).ne'
  convert (h₁.fun_sub h₂).exp using 1
  simp [odds,Echo.pair]
  ring

theorem d_speed (hx : x ∈ window) : HasDerivAt speed (accel x) x := by
  have hp := hx.1
  have hq := sub_pos.mpr (small hx).2
  have h₁ := (((hasDerivAt_id' x).fun_inv hp.ne').fun_pow 3).const_mul 2
  have h₂ := ((((hasDerivAt_id' x).const_sub 1).fun_inv hq.ne').fun_pow 3).const_mul 2
  convert h₂.fun_sub h₁ using 1
  norm_num [accel]
  field_simp
  ring

theorem d_wall (hx : x ∈ window) : HasDerivAt wall (grad x) x := by
  have he : HasDerivAt Echo.pair (speed x) x := derivative_pair (small hx)
  have hp := pair_pos hx
  convert ((d_odds hx).const_add 1).div he hp.ne' using 1
  unfold grad
  field_simp

theorem d_grad (hx : x ∈ window) : HasDerivAt grad (bend x) x := by
  have he : HasDerivAt Echo.pair (speed x) x := derivative_pair (small hx)
  have hp := pair_pos hx
  have hd := d_odds hx
  have ht := ((hd.const_add 1).fun_mul (d_speed hx)).div (he.fun_pow 2) (by positivity)
  convert hd.neg.sub ht using 1
  norm_num [bend]
  field_simp
  ring


theorem bend_nonnegative (hx : x ∈ window) : 0 ≤ bend x := by
  have hp := pair_pos hx
  have ho := odds_pos x
  have hx' := hx.1
  have hv := sub_pos.mpr (small hx).2
  have he : 1 ≤ odds x := one_le_exp_iff.mpr
    (sub_nonneg.mpr ((inv_le_inv₀ hv hx').mpr (by linarith [hx.2])))
  have h₁ : -(2*x⁻¹) ≤ speed x/Echo.pair x := by
    rw [le_div_iff₀ hp,speed,Echo.pair]
    have h₂ : 0 ≤ x⁻¹ * ((1-x)⁻¹)^2 := by positivity
    have h₃ : 0 ≤ ((1-x)⁻¹)^3 := by positivity
    linarith
  have h₂ : accel x/Echo.pair x^2 ≤ 6 := by
    rw [div_le_iff₀ (by positivity),accel,Echo.pair]
    nlinarith [mul_nonneg (sq_nonneg x⁻¹) (sq_nonneg (1-x)⁻¹)]
  have hi : 8 ≤ x⁻¹ := (le_inv_comm₀ (by norm_num) hx').mpr (by
    rw [inv_eq_one_div];exact hx.2)
  have hb : 12 ≤ Echo.pair x-2*x⁻¹ := by
    unfold Echo.pair
    nlinarith [sq_nonneg (1-x)⁻¹]
  have he' : 0 ≤ 2*(1+odds x)*speed x^2/Echo.pair x^3 := by positivity
  unfold bend
  linarith [mul_le_mul_of_nonneg_left hb ho.le,mul_le_mul_of_nonneg_left h₁ ho.le,
    mul_le_mul_of_nonneg_left h₂ (add_pos one_pos ho).le]

theorem grad_mono : MonotoneOn grad window := by
  have hd : DifferentiableOn ℝ grad window :=
    fun _ h => (d_grad h).differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _) hd.continuousOn (hd.mono interior_subset)
  intro y hy
  have h : y ∈ window := interior_subset hy
  rw [(d_grad h).deriv]
  exact bend_nonnegative h

theorem intercept (hx : x ∈ window) (hy : y ∈ window) :
    wall x + grad x*(y-x) ≤ wall y := by
  have hc {a b : ℝ} (ha : a ∈ window) (hb : b ∈ window) (h : a < b) :
      ∃ c ∈ Ioo a b, grad c = (wall b-wall a)/(b-a) := by
    have h' : Icc a b ⊆ window := fun _ hz =>
      ⟨ha.1.trans_le hz.1,hz.2.trans hb.2⟩
    exact exists_hasDerivAt_eq_slope wall grad h
      (fun _ ht => (d_wall (h' ht)).continuousAt.continuousWithinAt)
      (fun _ ht => d_wall (h' (Ioo_subset_Icc_self ht)))
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨z,hz,he⟩ := hc hx hy h
    have hm := grad_mono hx (show z ∈ window from ⟨hx.1.trans hz.1,hz.2.le.trans hy.2⟩) hz.1.le
    linarith [(eq_div_iff (sub_pos.mpr h).ne').mp he,
      mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h.le)]
  · simp [h]
  obtain ⟨z,hz,he⟩ := hc hy hx h
  have hm := grad_mono (show z ∈ window from ⟨hy.1.trans hz.1,hz.2.le.trans hx.2⟩) hx hz.2.le
  linarith [(eq_div_iff (sub_pos.mpr h).ne').mp he,
    mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h.le)]

end Water.Calibrate
