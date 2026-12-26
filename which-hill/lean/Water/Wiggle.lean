import Water.RootRule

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

open scoped NNReal
open Thread (compact_lip)

/-! A finite crossing for the intermediate swing. Pass through
the seam using quadratic time. A wiggle that looks singular as
a function of y then has a uniformly bounded derivative. -/

def wiggle (t : ℝ) := t^2*sin t⁻¹
def slide (t : ℝ) := t*|t|
def clock (t : ℝ) : Plane := (slide t,wiggle (max t 0))

theorem wiggle_rate (t : ℝ) : HasDerivAt wiggle (2*t*sin t⁻¹ - cos t⁻¹) t ∨
    (t = 0 ∧ HasDerivAt wiggle 0 0) := by
  by_cases h : t = 0
  · refine Or.inr ⟨h,?_⟩
    rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_zero_iff_abs_tendsto_zero]
    have ht : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousWithinAt
        (x:=(0:ℝ)) (s:={(0:ℝ)}ᶜ)).tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : x ≠ 0 := hx
    simp only [Function.comp_apply,zero_add,wiggle,zero_pow (by decide : 2 ≠ 0),zero_mul,
      sub_zero,smul_eq_mul,← mul_assoc]
    rw [show x⁻¹*x^2=x by field_simp,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  left
  convert ((hasDerivAt_id' t).fun_pow 2).fun_mul (hasDerivAt_inv h).sin using 1
  norm_num
  field_simp
  ring

theorem wiggle_lip : LipschitzOnWith 3 wiggle (Icc 0 1) := by
  apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_deriv_le (𝕜:=ℝ)
  · intro t _
    rcases wiggle_rate t with h|⟨rfl,h⟩ <;> exact h.differentiableAt
  intro t ht
  apply NNReal.coe_le_coe.mp
  simp only [coe_nnnorm,Real.norm_eq_abs,NNReal.coe_ofNat]
  rcases wiggle_rate t with h|⟨rfl,h⟩
  · rw [h.deriv]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.1)]
    linarith [ht.2,abs_cos_le_one t⁻¹,
      mul_le_of_le_one_right ht.1 (abs_sin_le_one t⁻¹)]
  rw [h.deriv,abs_zero]
  norm_num

theorem slide_lip : LipschitzOnWith 2 slide times := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  have hx : |a| ≤ 1 := abs_le.mpr ha
  have hy : |b| ≤ 1 := abs_le.mpr hb
  simp only [Real.dist_eq,NNReal.coe_ofNat,slide]
  rw [show a*|a|-b*|b| = a*(|a|-|b|)+(a-b)*|b| by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_abs]
  linarith [abs_abs_sub_abs_le_abs_sub a b,
    mul_le_of_le_one_left (abs_nonneg (|a|-|b|)) hx,
    mul_le_of_le_one_right (abs_nonneg (a-b)) hy]

theorem half (ht : t ∈ times) : max t 0 ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le ht.2 zero_le_one⟩

theorem clock_lip : LipschitzOnWith (max 2 (3*1)) clock times := by
  have he : LipschitzOnWith 1 (fun t => max t 0) times := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using abs_max_sub_max_le_abs x y 0
  exact slide_lip.prodMk (wiggle_lip.comp he fun _ => half)

theorem slide_in (ht : t ∈ times) : slide t ∈ times := by
  have h : |t| ≤ 1 := abs_le.mpr ht
  apply abs_le.mp
  rw [slide,abs_mul,abs_abs]
  exact mul_le_one₀ h (abs_nonneg _) h

theorem wiggle_in (ht : t ∈ Icc (0:ℝ) 1) : |wiggle t| ≤ 1 := by
  rw [wiggle,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_one₀ (pow_le_one₀ ht.1 ht.2) (abs_nonneg _) (abs_sin_le_one _)

theorem clock_inside : MapsTo clock times frame := by
  intro t ht
  have hh := slide_in ht
  have hi := abs_le.mp (wiggle_in (half ht))
  exact in_square ⟨by linarith [hh.1],by linarith [hh.2]⟩
    ⟨by linarith [hi.1],by linarith [hi.2]⟩

end Water.RootRidge
