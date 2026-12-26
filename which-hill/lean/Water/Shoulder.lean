import Water.Near

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Fare
open Paired Paired.Sard

open Last RootRidge FixedFloor
open scoped NNReal

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! Focus on a block of order N³ turns. Move back just 1/N radians
from the eastern extreme instead of using the centre of the turn.
The cosine gap is of order N⁻². The gain in the exponential factor
between the two measurements has logarithm of order at most N². -/

def toll (N : ℝ) := N⁻¹^2/16384
def shoulder (N : ℝ) (n : ℕ) := atTurn (N⁻¹+π/2) n
def fine (N : ℝ) := exp (-100*N^6)
def mark (N : ℝ) (n : ℕ) := exp (-(4*shoulder N n)⁻¹ -16*N^2)

variable {N : ℝ} {n : ℕ}

theorem half_pi : (1:ℝ) ≤ π/2 := by
  have h := Real.sin_le (show 0 ≤ π/2 by positivity)
  rwa [Real.sin_pi_div_two] at h

theorem toll_range (h : 4 ≤ N) : toll N ∈ Ioc (0:ℝ) (1/16384) := by
  have hn : 1 ≤ N := by linarith
  have hi : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have hp : 0 < N := by linarith
  refine ⟨by unfold toll;positivity,?_⟩
  unfold toll
  nlinarith [inv_pos.mpr hp]

theorem fraction (h : 4 ≤ N) : 0 < N⁻¹ ∧ N⁻¹ ≤ 1 :=
  ⟨inv_pos.mpr (by linarith),inv_le_one_of_one_le₀ (by linarith)⟩

theorem cos_gap (h : 4 ≤ N) :
    0 ≤ cos N⁻¹ ∧ cos N⁻¹ ≤ 1 - N⁻¹^2/8 := by
  obtain ⟨hp,hi⟩ := fraction h
  have hx : |N⁻¹| ≤ π := by rw [abs_of_pos hp];linarith [half_pi]
  have hh : 1/8 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pi_le_four,pi_pos]
  refine ⟨?_,(cos_le_one_sub_mul_cos_sq hx).trans ?_⟩
  · exact le_trans (by nlinarith) one_sub_sq_div_two_le_cos
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg N⁻¹)]

theorem order (h : 4 ≤ N) (n : ℕ) :
    westRow n ≤ shoulder N n ∧ shoulder N n ≤ eastRow n := by
  obtain ⟨hp,hi⟩ := fraction h
  exact ⟨earlier_turn (by positivity) (by linarith [half_pi]),earlier_turn
    (by positivity) (by linarith)⟩

theorem powers (h : 4 ≤ N) : 1 ≤ N^2 ∧ 8 ≤ N^3 ∧ 16*N^2 ≤ N^6 := by
  have h₂ : 4 ≤ N^2 := by nlinarith
  have h₄ : 16 ≤ N^4 := by nlinarith [sq_nonneg (N^2-4)]
  exact ⟨by linarith,by nlinarith,by linarith [mul_le_mul_of_nonneg_right h₄ (sq_nonneg N)]⟩

theorem angles (h : 4 ≤ N) (hn : N^3 ≤ n) (hu : (n:ℝ) ≤ 2*N^3) :
    4*N^3 ≤ π/2+n*(2*π) ∧ π/2+n*(2*π) ≤ 17*N^3 := by
  constructor
  · linarith [half_pi,mul_le_mul_of_nonneg_left half_pi (Nat.cast_nonneg (α:=ℝ) n)]
  linarith [Real.pi_le_four,(powers h).2.1,
    mul_le_mul_of_nonneg_left Real.pi_le_four (Nat.cast_nonneg (α:=ℝ) n)]

theorem exponents (h : 4 ≤ N) (hn : N^3 ≤ n) (hu : (n:ℝ) ≤ 2*N^3) :
    4*N^6 ≤ (4*shoulder N n)⁻¹ ∧ (4*shoulder N n)⁻¹ ≤ 81*N^6 ∧
    (4*shoulder N n)⁻¹ - (4*eastRow n)⁻¹ ≤ 9*N^2 := by
  rw [shoulder,eastRow,scale,scale]
  obtain ⟨hl,hr⟩ := angles h hn hu
  obtain ⟨hp,hi⟩ := fraction h
  have he := (powers h).2.1
  have hd : N⁻¹+π/2+n*(2*π) ≤ 18*N^3 := by linarith
  refine ⟨?_,?_,?_⟩
  · have hk : 4*N^3 ≤ N⁻¹+π/2+n*(2*π) := by linarith
    linarith [pow_le_pow_left₀ (by linarith) hk 2]
  · linarith [pow_le_pow_left₀ (by linarith) hd 2]
  have hx := mul_le_mul_of_nonneg_right hr hp.le
  rw [show 17*N^3*N⁻¹ = 17*N^2 by have hh : 0 < N := (by linarith);field_simp] at hx
  nlinarith [(powers h).1]


theorem shallow_turn (h : 4 ≤ N) (hn : N^3 ≤ n) (ht : 0 < t) :
    atTurn t n ∈ shallow := by
  have he : 16 ≤ t+n*(2*π) := by
    linarith [half_pi,(powers h).2.1,
      mul_le_mul_of_nonneg_left half_pi (Nat.cast_nonneg (α:=ℝ) n)]
  refine ⟨by unfold atTurn;positivity,?_⟩
  unfold atTurn
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 16) he
  rw [one_div (t+n*(2*π))] at hi
  exact (pow_le_pow_left₀ (by positivity) hi 2).trans (by norm_num)

theorem saved (h : 4 ≤ N) (hn : N^3 ≤ n) (hu : (n:ℝ) ≤ 2*N^3) :
    fine N ≤ mark N n := by
  unfold fine mark
  exact exp_le_exp.mpr (by linarith [(exponents h hn hu).2.1,(powers h).2.2,(powers h).1])

end Water.Fare
