import Water.Shoulder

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


variable {N : ℝ} {n : ℕ}

/-! A short crossing of one bend must stay close to the centre line.
There is still enough of the bump on the shoulder, but too little of
it at the extreme. -/

theorem read_centre (hu : 98 ≤ u) (ht : 0 ≤ t) (hy : atTurn t n ∈ shallow) :
    centre u (atTurn t n) = gain u * sin t / 16 := by
  rw [swing_near _ hy.2,reads ht hy.1,bonus_off hu,zero_mul,add_zero,
    mul_one,sin_add_nat_mul_two_pi]

theorem at_east (hu : 98 ≤ u) (hy : eastRow n ∈ shallow) :
    centre u (eastRow n) = gain u / 16 := by
  rw [eastRow,read_centre hu (by positivity) hy,sin_pi_div_two,mul_one]

theorem at_west (hu : 98 ≤ u) (hy : westRow n ∈ shallow) :
    centre u (westRow n) = -gain u / 16 := by
  rw [westRow,read_centre hu (by positivity) hy,sin_add_pi,sin_pi_div_two];ring

theorem at_shoulder (hu : 98 ≤ u) (h : 4 ≤ N) (hy : shoulder N n ∈ shallow) :
    centre u (shoulder N n) = gain u * cos N⁻¹ / 16 := by
  have hp := (fraction h).1
  rw [shoulder,read_centre hu (by positivity) hy,sin_add_pi_div_two]

theorem reserve (hu : 98 ≤ u) (h : 4 ≤ N) (hy : shoulder N n ∈ shallow)
    (hx : |x| ≤ 2*toll N) :
    exp (-16*N^2) ≤ bump (x-centre u (shoulder N n)) := by
  have hp : 0 < N := by linarith
  have ht : N⁻¹^2 ≤ 1 := by
    have h' := (toll_range h).2
    unfold toll at h'
    linarith
  have hs : N⁻¹^2/16 ∈ Ioc (0:ℝ) (1/2) := ⟨by positivity,by linarith⟩
  have hw := (Thread.step_small hs).1
  rw [show (N⁻¹^2/16)⁻¹ = 16*N^2 by field_simp] at hw
  rw [neg_mul]
  apply hw.trans
  apply smoothTransition.monotone
  rw [at_shoulder hu h hy]
  have hc := (mul_le_of_le_one_left (cos_gap h).1 (gain_bound u).2).trans (cos_gap h).2
  have hd := mul_nonneg (gain_bound u).1 (cos_gap h).1
  rw [abs_le] at hx
  unfold toll at hx
  have hh : |16*x-gain u*cos N⁻¹| ≤ 1 - N⁻¹^2/16 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg N⁻¹]
  have hk := mul_le_of_le_one_right (abs_nonneg (16*x-gain u*cos N⁻¹)) (hh.trans (by linarith [sq_nonneg N⁻¹]))
  rw [← sq,sq_abs] at hk
  linarith

theorem loses (hu : 98 ≤ u) (h : 4 ≤ N) (hy : eastRow n ∈ shallow)
    (hc : 1-gain u ≤ toll N) (hx : |x| ≤ 2*toll N) :
    bump (x-centre u (eastRow n)) ≤ exp (2 - 128*N^2) := by
  have hp : 0 < N := by linarith
  have ht : N⁻¹^2 ≤ 1 := by
    have h' := (toll_range h).2
    unfold toll at h'
    linarith
  have hs : N⁻¹^2/128 ∈ Ioc (0:ℝ) (1/2) := ⟨by positivity,by linarith⟩
  have hw := (Thread.step_small hs).2
  rw [show (N⁻¹^2/128)⁻¹ = 128*N^2 by field_simp] at hw
  apply le_trans _ hw
  apply smoothTransition.monotone
  rw [at_east hu hy]
  rw [abs_le] at hx
  unfold toll at hx hc
  linarith [sq_nonneg (1+16*x-gain u),sq_nonneg N⁻¹]

end Water.Fare
