import Grooves.BaseBand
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

/-- The x cutoff, the signed opening across the strip and the amount
    of height restored away from the strip. -/
def marker (x : ℝ) := joinH (s.η/4) (s.c*x) (s.c*(-x))
def T (p : Plane) := rise 1 ((s.V p-s.marker p.1-s.η)/s.η)
def S (y : ℝ) := rise 1 (y/s.a)-rise 1 (-y/s.a)
def w := 1-s.phi (2*s.a)
def K (y : ℝ) := rise 1 ((1-s.phi y)/s.w)

theorem marker_bounds (x : ℝ) : s.marker x ∈ Icc (s.c*|x|) (s.c*|x|+s.η/4) := by
  have hm : max (s.c*x) (s.c*(-x)) = s.c*|x| := by
    rw [← mul_max_of_nonneg _ _ (by linarith [s.cp] : 0 ≤ s.c),← abs_eq_max_neg]
  rw [← hm]
  exact joinH_bounds (by linarith [s.hp]) _ _

theorem marker_even (x : ℝ) : s.marker (-x) = s.marker x := by
  rw [marker,marker,neg_neg,joinH_comm]

theorem marker_lip (x y : ℝ) : |s.marker x-s.marker y| ≤ s.c*|x-y| := by
  apply joinH_lip (by linarith [s.hp])
  · rw [← mul_sub,abs_mul,abs_of_pos (by linarith [s.cp] : 0 < s.c)]
  rw [← mul_sub,abs_mul,abs_of_pos (by linarith [s.cp] : 0 < s.c),neg_sub_neg,abs_sub_comm]

@[fun_prop] theorem marker_smooth : ContDiff ℝ ∞ s.marker :=
  (joinH_smooth _).comp (f:=fun x => (s.c*x,s.c*(-x))) (by fun_prop)

@[fun_prop] theorem T_smooth : ContDiff ℝ ∞ s.T := by unfold T;fun_prop
@[fun_prop] theorem S_smooth : ContDiff ℝ ∞ s.S := by unfold S;fun_prop
@[fun_prop] theorem K_smooth : ContDiff ℝ ∞ s.K := by unfold K;fun_prop

theorem T_bounds (p : Plane) : s.T p ∈ Icc (0:ℝ) 1 := rise_bounds zero_lt_one _

theorem T_turn (x y : ℝ) : s.T (-x,-y) = s.T (x,y) := by
  simp only [T,V_even,V_flip,marker_even]

theorem T_open (h : s.T (x,y) ≠ 0) : s.c*|x|+s.η < s.V (x,y) := by
  by_contra! hh
  apply h
  apply rise_lo zero_lt_one
  exact div_nonpos_of_nonpos_of_nonneg (by
    change s.V (x,y)-s.marker x-s.η ≤ 0
    linarith [(s.marker_bounds x).1]) s.hp.le

theorem T_full (h : s.c*|x|+3*s.η ≤ s.V (x,y)) : s.T (x,y) = 1 := by
  apply rise_hi zero_lt_one
  rw [le_div_iff₀ s.hp]
  change 1*s.η ≤ s.V (x,y)-s.marker x-s.η
  linarith [(s.marker_bounds x).2,s.hp]

theorem T_lip (x y u v : ℝ) : |s.T (x,y)-s.T (u,v)| ≤
    (2/s.η)*(|s.V (x,y)-s.V (u,v)| + s.c*|x-u|) := by
  apply (rise_lip zero_lt_one _ _).trans
  change (1+1)*|(s.V (x,y)-s.marker x-s.η)/s.η-(s.V (u,v)-s.marker u-s.η)/s.η| ≤ _
  rw [← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_comm,abs_div,abs_of_pos s.hp,
    div_mul_eq_mul_div,← mul_div_assoc,show (1:ℝ)+1 = 2 by norm_num]
  apply div_le_div_of_nonneg_right _ s.hp.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (abs_sub _ _).trans (add_le_add le_rfl (s.marker_lip _ _))

theorem S_odd (y : ℝ) : s.S (-y) = -s.S y := by rw [S,S,neg_neg];ring

theorem S_bound (y : ℝ) : |s.S y| ≤ 1 := by
  have a := rise_bounds zero_lt_one (y/s.a)
  have b := rise_bounds zero_lt_one (-y/s.a)
  rw [S,abs_le]
  constructor <;> linarith [a.1,a.2,b.1,b.2]

theorem S_right (h : s.a ≤ y) : s.S y = 1 := by
  rw [S,rise_hi zero_lt_one ((le_div_iff₀ s.ap).mpr (by linarith)),
    rise_lo zero_lt_one (div_nonpos_of_nonpos_of_nonneg (by linarith [s.ap]) s.ap.le),sub_zero]

theorem S_left (h : y ≤ -s.a) : s.S y = -1 := by
  have h₁ := s.S_right (show s.a ≤ -y by linarith)
  rw [s.S_odd] at h₁
  linarith

theorem S_abs (h : s.a ≤ |y|) : |s.S y| = 1 := by
  rcases le_total 0 y with h₁|h₁
  · rw [abs_of_nonneg h₁] at h
    rw [s.S_right h,abs_one]
  rw [abs_of_nonpos h₁] at h
  rw [s.S_left (by linarith : y ≤ -s.a),abs_neg,abs_one]

theorem S_lip (x y : ℝ) : |s.S x-s.S y| ≤ 4/s.a*|x-y| := by
  have hu := rise_lip zero_lt_one (x/s.a) (y/s.a)
  have hv := rise_lip zero_lt_one (-x/s.a) (-y/s.a)
  rw [← sub_div,abs_div,abs_of_pos s.ap] at hu
  rw [← sub_div,neg_sub_neg,abs_div,abs_of_pos s.ap,abs_sub_comm y x] at hv
  rw [S,S,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith

theorem w_pos : 0 < s.w := by
  have ha : |s.a| = s.a := abs_of_pos s.ap
  have hb : |2*s.a| = 2*s.a := abs_of_pos (mul_pos (by norm_num) s.ap)
  have h := s.phi_strict ha.ge (by linarith [s.ap] : |s.a| < |2*s.a|) (by linarith [s.ah])
  rw [s.phi_in ha.le] at h
  exact sub_pos.mpr h

theorem K_even (x : ℝ) : s.K (-x) = s.K x := by rw [K,K,phi_even]
theorem K_bounds (x : ℝ) : s.K x ∈ Icc (0:ℝ) 1 := rise_bounds zero_lt_one _

theorem K_low (h : |x| ≤ s.a) : s.K x = 0 := by
  rw [K,s.phi_in h,sub_self,zero_div,rise_lo zero_lt_one le_rfl]

theorem K_high (h : 2*s.a ≤ |x|) : s.K x = 1 := by
  have hh : |2*s.a| ≤ |x| := by rw [abs_of_pos (mul_pos (by norm_num) s.ap)];exact h
  apply rise_hi zero_lt_one
  rw [le_div_iff₀ s.w_pos,one_mul,w]
  exact sub_le_sub_left (s.phi_mono hh) _

theorem K_lip (x y : ℝ) : |s.K x-s.K y| ≤ 2/s.w*|s.phi x-s.phi y| := by
  apply (rise_lip zero_lt_one _ _).trans
  rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos s.w_pos,abs_sub_comm]
  exact le_of_eq (by ring)

theorem T_even (x y : ℝ) : s.T (-x,y) = s.T (x,y) := by
  simp only [T,V_even,marker_even]

theorem T_flip (x y : ℝ) : s.T (x,-y) = s.T (x,y) := by simp only [T,V_flip]

theorem S_strict (hx : -s.a ≤ x) (h : x < y) (hy : y ≤ s.a) : s.S x < s.S y := by
  have inc {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ s.a) :
      rise 1 (u/s.a) < rise 1 (v/s.a) :=
    rise_strict zero_lt_one le_rfl
      ⟨div_nonneg hu s.ap.le,(div_le_iff₀ s.ap).mpr (by linarith)⟩
      ⟨div_nonneg (hu.trans huv.le) s.ap.le,(div_le_iff₀ s.ap).mpr (by linarith)⟩
      (div_lt_div_of_pos_right huv s.ap)
  have mono {u v : ℝ} (hh : u ≤ v) : rise 1 (u/s.a) ≤ rise 1 (v/s.a) :=
    rise_mono zero_lt_one (div_le_div_of_nonneg_right hh s.ap.le)
  unfold S
  by_cases hx0 : 0 ≤ x
  · linarith [inc hx0 h hy,mono (neg_le_neg h.le)]
  by_cases hy0 : y ≤ 0
  · linarith [inc (neg_nonneg.mpr hy0) (neg_lt_neg h) (show -x ≤ s.a by linarith),mono h.le]
  linarith [inc le_rfl (lt_of_not_ge hy0) hy,mono (le_of_not_ge hx0),mono (neg_le_neg h.le)]

end Spec

end Sharp
end Grooves
