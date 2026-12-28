import Grooves.Tents
import Grooves.Join
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

/-- L is the cap in metres per kilometre, δ the uniform error tolerance,
    and η the strict margin used in approaching the cap. -/
structure Spec where
  L : ℝ
  η : ℝ
  δ : ℝ
  accuracy : 0 < δ
  hp : 0 < η
  small : η < 1/100
  room : 8*η < L-800

namespace Spec
variable (s : Spec)

def c := 400+s.η
def d := 400+2*s.η
def h := s.η/100
def R := 1-(800+4*s.η)/s.L
def a := s.η/(1000*s.L)
def mix := s.η/100000
def gap := s.h/100

theorem large : 800 < s.L := by linarith [s.hp,s.room]
theorem lp : 0 < s.L := by linarith [s.large]
theorem cp : 400 < s.c := by unfold c;linarith [s.hp]
theorem cd : s.c < s.d := by unfold c d;linarith [s.hp]
theorem ds : s.d < 401 := by unfold d;linarith [s.small]
theorem pos : 0 < s.h := by unfold h;linarith [s.hp]
theorem hs : s.h < s.η := by unfold h;linarith [s.hp]
theorem gp : 0 < s.gap := by unfold gap;linarith [s.pos]
theorem ap : 0 < s.a := by unfold a;have := s.hp;have := s.lp;positivity
theorem aw : s.L*s.a = s.η/1000 := by unfold a;have := s.lp;field_simp
theorem ah : s.a < 1/100 := by nlinarith [s.aw,s.large,s.small,s.ap]
theorem gap_le : s.gap ≤ s.η/1000 := by unfold gap h;linarith [s.hp]

theorem Rp : 0 < s.R := by
  unfold R
  rw [sub_pos,div_lt_iff₀ s.lp]
  linarith [s.hp,s.room]

theorem Rs : s.R < 1 := sub_lt_self _ (div_pos (by linarith [s.hp]) s.lp)

theorem length_R : s.L*s.R = s.L-800-4*s.η := by
  rw [R,mul_sub,mul_one,mul_div_cancel₀ _ s.lp.ne']
  ring

theorem mp : 0 < s.mix := by unfold mix;linarith [s.hp]
theorem ms : s.mix < 1/1000000 := by unfold mix;linarith [s.small]

theorem room_x : 2*s.d+4*s.h+2*s.η < s.L := by
  unfold d h
  linarith [s.hp,s.room]

end Spec

/-- Even transition in the absolute coordinate, smooth also at zero. -/
def evenRise (e a b x : ℝ) := rise e ((|x|-a)/b)

variable {e a b x y : ℝ}

theorem evenRise_eq (he : 0 < e) (ha : 0 ≤ a) (hb : 0 < b) (x : ℝ) :
    evenRise e a b x = rise e ((x-a)/b) + rise e ((-x-a)/b) := by
  unfold evenRise
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,rise_lo he
      (div_nonpos_of_nonpos_of_nonneg (by linarith : -x-a ≤ 0) hb.le),add_zero]
  rw [abs_of_nonpos hx,rise_lo he
    (div_nonpos_of_nonpos_of_nonneg (by linarith : x-a ≤ 0) hb.le),zero_add]

theorem evenRise_smooth (he : 0 < e) (ha : 0 ≤ a) (hb : 0 < b) :
    ContDiff ℝ ∞ (evenRise e a b) := by
  rw [show evenRise e a b = fun x => rise e ((x-a)/b) + rise e ((-x-a)/b)
    from funext (evenRise_eq he ha hb)]
  fun_prop

theorem evenRise_lip (he : 0 < e) (a : ℝ) (hb : 0 < b) (x y : ℝ) :
    |evenRise e a b x-evenRise e a b y| ≤ ((1+e)/b)*|x-y| := by
  apply (rise_lip he _ _).trans
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hb,← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_abs_sub_abs_le_abs_sub x y) (by positivity)) hb.le

theorem evenRise_mono (he : 0 < e) (a : ℝ) (hb : 0 < b) (hx : |x| ≤ |y|) :
    evenRise e a b x ≤ evenRise e a b y :=
  rise_mono he (div_le_div_of_nonneg_right (sub_le_sub hx le_rfl) hb.le)

theorem evenRise_strict (he : 0 < e) (hu : e ≤ 1) (hb : 0 < b)
    (h1 : a ≤ |x|) (h2 : |x| < |y|) (h3 : |y| ≤ a+b) :
    evenRise e a b x < evenRise e a b y := by
  apply rise_strict he hu
  · constructor
    · exact div_nonneg (sub_nonneg.mpr h1) hb.le
    rw [div_le_iff₀ hb];linarith
  · constructor
    · exact div_nonneg (sub_nonneg.mpr (h1.trans h2.le)) hb.le
    rw [div_le_iff₀ hb];linarith
  exact div_lt_div_of_pos_right (by linarith) hb

end Sharp
end Grooves
