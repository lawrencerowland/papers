import Grooves.Scale
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Spec
variable (s : Spec) {x y u v : ℝ}

def principal (y : ℝ) := evenRise (1/1000) (3*s.a) (500/s.L) y
def tail (y : ℝ) := evenRise 1 s.a (2-s.a) y
def phi (y : ℝ) := 1-((1-s.mix)*s.principal y + s.mix*s.tail y)

theorem wp : 0 < 500/s.L := div_pos (by norm_num) s.lp
theorem ws : 500/s.L < 1 := (div_lt_iff₀ s.lp).mpr (by linarith [s.large])
theorem tap : 1 < 2-s.a := by linarith [s.ah]

@[fun_prop] theorem principal_smooth : ContDiff ℝ ∞ s.principal :=
  evenRise_smooth (by norm_num) (by linarith [s.ap]) s.wp

@[fun_prop] theorem tail_smooth : ContDiff ℝ ∞ s.tail :=
  evenRise_smooth zero_lt_one s.ap.le (by linarith [s.tap])

@[fun_prop] theorem phi_smooth : ContDiff ℝ ∞ s.phi := by unfold phi;fun_prop

theorem phi_even (y : ℝ) : s.phi (-y) = s.phi y := by
  simp only [phi,principal,tail,evenRise,abs_neg]

theorem principal_lo (h : |y| ≤ 3*s.a) : s.principal y = 0 :=
  rise_lo (by norm_num) (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) s.wp.le)

theorem principal_hi (h : 3*s.a+500/s.L ≤ |y|) : s.principal y = 1 :=
  rise_hi (by norm_num) ((le_div_iff₀ s.wp).mpr (by linarith))

theorem phi_in (h : |y| ≤ s.a) : s.phi y = 1 := by
  have ht : s.tail y = 0 := rise_lo zero_lt_one
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by linarith [s.tap]))
  rw [phi,s.principal_lo (by linarith [s.ap] : |y| ≤ 3*s.a),ht];ring

theorem phi_rim (h : 2 ≤ |y|) : s.phi y = 0 := by
  have ht : s.tail y = 1 := rise_hi zero_lt_one
    ((le_div_iff₀ (by linarith [s.tap] : 0 < 2-s.a)).mpr (by linarith))
  rw [phi,s.principal_hi (by linarith [s.ah,s.ws] : 3*s.a+500/s.L ≤ |y|),ht];ring

theorem phi_mono (h : |x| ≤ |y|) : s.phi y ≤ s.phi x := by
  unfold phi
  apply sub_le_sub_left
  exact add_le_add (mul_le_mul_of_nonneg_left (evenRise_mono (by norm_num) _ s.wp h)
    (by linarith [s.ms])) (mul_le_mul_of_nonneg_left
      (evenRise_mono zero_lt_one _ (by linarith [s.tap] : 0 < 2-s.a) h) s.mp.le)

theorem phi_strict (hx : s.a ≤ |x|) (h : |x| < |y|) (hy : |y| ≤ 2) :
    s.phi y < s.phi x := by
  unfold phi
  apply sub_lt_sub_left
  refine add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (evenRise_mono (by norm_num) _ s.wp h.le)
      (by linarith [s.ms])) ?_
  apply mul_lt_mul_of_pos_left _ s.mp
  exact evenRise_strict zero_lt_one le_rfl (by linarith [s.tap]) hx h (by linarith)

theorem phi_bounds (y : ℝ) : s.phi y ∈ Icc (0:ℝ) 1 := by
  have hl := s.phi_mono (show |y| ≤ |(|y|+2)| by
    rw [abs_of_nonneg (show 0 ≤ |y|+2 by positivity)];linarith)
  have hh := s.phi_mono (show |(0:ℝ)| ≤ |y| by rw [abs_zero];exact abs_nonneg _)
  rw [s.phi_rim (by rw [abs_of_nonneg (by positivity : 0 ≤ |y|+2)];simp : 2 ≤ |(|y|+2)|)] at hl
  rw [s.phi_in (by rw [abs_zero];exact s.ap.le : |(0:ℝ)| ≤ s.a)] at hh
  exact ⟨hl,hh⟩

theorem phi_pos (h : |y| < 2) : 0 < s.phi y := by
  rcases le_total |y| s.a with ha|ha
  · rw [s.phi_in ha];norm_num
  have hu : |(2:ℝ)| = 2 := by norm_num
  rw [← s.phi_rim hu.ge]
  exact s.phi_strict ha (h.trans_eq hu.symm) hu.le

theorem tail_lip (x y : ℝ) : |s.tail x-s.tail y| ≤ 2*|x-y| := by
  apply (evenRise_lip zero_lt_one s.a (by linarith [s.tap] : 0 < 2-s.a) x y).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_iff₀ (by linarith [s.tap] : 0 < 2-s.a)]
  linarith [s.tap]

theorem phi_fine (hx : |x| ≤ 3*s.a) (hy : |y| ≤ 3*s.a) :
    401*|s.phi x-s.phi y| ≤ s.η*|x-y| := by
  rw [phi,phi,s.principal_lo hx,s.principal_lo hy,sub_sub_sub_cancel_left,
    add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos s.mp,abs_sub_comm]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (s.tail_lip x y) s.mp.le) (by norm_num : (0:ℝ) ≤ 401)).trans
  unfold mix
  nlinarith [mul_nonneg s.hp.le (abs_nonneg (x-y))]

theorem phi_lip (x y : ℝ) : 401*|s.phi x-s.phi y| ≤ 0.81*s.L*|x-y| := by
  have hm : |s.principal x-s.principal y| ≤ (1.001*s.L/500)*|x-y| := by
    apply (evenRise_lip (by norm_num : (0:ℝ) < 1/1000) _ s.wp x y).trans
    rw [div_div_eq_mul_div]
    exact le_of_eq (by ring)
  have h : |s.phi x-s.phi y| ≤ 1.001*s.L/500*|x-y|+s.mix*(2*|x-y|) := by
    rw [phi,phi,sub_sub_sub_cancel_left,abs_sub_comm,add_sub_add_comm,
      ← mul_sub,← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [s.ms] : 0 ≤ 1-s.mix),abs_of_pos s.mp]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _)
      (by linarith [s.mp] : 1-s.mix ≤ 1)).trans hm)
      (mul_le_mul_of_nonneg_left (s.tail_lip x y) s.mp.le)
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 401)).trans
  have h₁ : 401*(1.001*s.L/500+2*s.mix) ≤ 0.81*s.L := by linarith [s.ms,s.large]
  linarith [mul_le_mul_of_nonneg_right h₁ (abs_nonneg (x-y))]

end Spec

end Sharp
end Grooves
