import Water.Together

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.RootRidge
open Paired Paired.Sard

open Last
open Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

open Polynomial Metric

/-! The phase 1/√y gives longitudinal spacing of order n⁻³.
A clock consisting of √y, sine and cosine has a polynomial velocity
after multiplication by y². The damped terrain remains smooth. -/

def phase (y : ℝ) := √y/y
abbrev Hands := ℝ × Plane
def hands (y : ℝ) : Hands := (√y,sin (phase y),cos (phase y))
abbrev Atlas := Space × Hands
abbrev includeBase := ContinuousLinearMap.inl ℝ Space Hands
def state (a : ℝ) (p : Space) : Atlas := (p,hands (p.2/a))

def rotate (a : ℝ) (z : Atlas) : Space →L[ℝ] Atlas :=
  dy.smulRight (0,z.2.1*z.1.2/2,-a*z.2.1*z.2.2.2/2,a*z.2.1*z.2.2.1/2)

theorem sqrt_rate (hy : y ≠ 0) : HasDerivAt (fun t : ℝ => √t) (√y/(2*y)) y := by
  convert Real.hasDerivAt_sqrt hy using 1
  rcases lt_or_gt_of_ne hy with h|h
  · simp [sqrt_eq_zero_of_nonpos h.le]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  nlinarith [sq_sqrt h.le]

theorem phase_rate (hy : y ≠ 0) : HasDerivAt phase (-(√y)/(2*y^2)) y := by
  convert (sqrt_rate hy).fun_div (hasDerivAt_id' y) hy using 1
  field_simp
  ring

theorem bounded (hy : y ≤ 1) : hands y ∈ closedBall (0:Hands) 1 := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
  exact max_le ((abs_of_nonneg (sqrt_nonneg y)).trans_le (sqrt_le_one.mpr hy))
    (max_le (abs_sin_le_one _) (abs_cos_le_one _))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) (P : ℝ[X]) {φ : Atlas → V} (p : Space)

def faded (a : ℝ) (P : ℝ[X]) (φ : Atlas → V) (p : Space) :=
  scaleAt P p • φ (state a p)

theorem dstate (ha : 0 < a) (hp : p.2 ≠ 0) :
    HasFDerivAt (state a) (includeBase + p.2⁻¹^2 • rotate a (state a p)) p := by
  have h := (hasDerivAt_id' p.2).div_const a
  have hs := (sqrt_rate (div_ne_zero hp ha.ne')).comp p.2 h
  have ht := (phase_rate (div_ne_zero hp ha.ne')).comp p.2 h
  have he := (hs.prodMk (ht.sin.prodMk ht.cos)).hasFDerivAt.comp p
    (show HasFDerivAt Prod.snd dy p by exact hasFDerivAt_snd)
  convert (hasFDerivAt_id p).prodMk he using 1
  apply ContinuousLinearMap.ext; intro v
  ext <;> simp [rotate,includeBase,state,hands,Last.dy] <;> field_simp

end Water.RootRidge
