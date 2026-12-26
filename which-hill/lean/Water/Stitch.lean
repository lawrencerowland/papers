import Water.Traverse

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


/-! For the smallest remaining turns, let t = √y, take
x = 4 G t² sin(1/t), and pay for the actual drops on this piece.
It always stays dry. Its map speed is bounded even at t = 0. -/

def stitch (u t : ℝ) : Plane := (4*gain u*wiggle t,t^2)
def seam (v : ℝ) := v⁻¹^3
def ticket (N : ℝ) := exp (-(N^6/8))

variable {N V : ℝ}

theorem seam_sq (v : ℝ) : seam v ^2 = rowV v := by unfold seam rowV;ring

theorem seam_bound (hv : 4 ≤ V) :
    0 < seam V ∧ seam V ≤ 1 ∧ seam V ≤ 1/V := by
  have hp : 0 < V := by linarith
  have hi : V⁻¹ ≤ 1 := (fraction hv).2
  have hh : seam V ≤ 1/V := by
    rw [seam,one_div]
    simpa using pow_le_pow_of_le_one (by positivity) hi (show 1 ≤ (3:ℕ) by norm_num)
  exact ⟨by unfold seam;positivity,hh.trans (by rwa [one_div]),hh⟩

theorem stitch_fits (u : ℝ) (hv : sin (V^3) = 0) : stitch u (seam V) = straightPoint (rowV V) := by
  have ht : (seam V)⁻¹ = V^3 := by rw [seam,inv_pow,inv_inv]
  simp only [stitch,straightPoint,wiggle,ht,hv,seam_sq,mul_zero]

theorem stitch_start (u : ℝ) : stitch u 0 = (0,0) := by simp [stitch,wiggle]

theorem phase_t (ht : 0 < t) : RootRidge.phase (t^2) = t⁻¹ := by
  rw [RootRidge.phase,sqrt_sq ht.le]
  field_simp

theorem stitch_offset (hu : 98 ≤ u) (ht : 0 < t) (hh : t^2 ≤ 1/128) :
    (stitch u t).1-centre u (t^2) = (4*t^2-1/16)*gain u*sin t⁻¹ := by
  rw [swing_near _ hh,bonus_off hu,phase_t ht]
  unfold stitch wiggle
  simp only
  ring

theorem stitch_size (u : ℝ) (hh : t^2 ≤ 1/128) : |(stitch u t).1| ≤ 1/32 := by
  rw [stitch,wiggle]
  simp only [abs_mul,abs_of_nonneg (gain_bound u).1,abs_of_nonneg (sq_nonneg t),
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  have hb := mul_le_of_le_one_right (sq_nonneg t) (abs_sin_le_one t⁻¹)
  have ha := mul_le_of_le_one_left (mul_nonneg (sq_nonneg t) (abs_nonneg (sin t⁻¹)))
    (gain_bound u).2
  linarith

theorem stitch_dry (hu : 98 ≤ u) (ht : 0 ≤ t) (hh : t^2 ≤ 1/128) :
    stitch u t ∈ frame ∧ 400 ≤ bank u (stitch u t) := by
  refine ⟨?_,?_⟩
  · rw [← square_eq]
    have h := abs_le.mp (stitch_size u hh)
    exact ⟨⟨by linarith [h.1],by linarith [h.2]⟩,
      ⟨by change (-2:ℝ) ≤ t^2;nlinarith,by change t^2 ≤ 2;linarith⟩⟩
  rcases ht.eq_or_lt with rfl|hp
  · rw [stitch_start,origin]
  refine step_band (x := (stitch u t).1) (y := t^2)
    ⟨by positivity,by linarith⟩ ?_
  rw [stitch_offset hu hp hh,abs_mul,abs_mul,
    abs_of_nonneg (gain_bound u).1,abs_of_nonpos (by linarith : 4*t^2-1/16 ≤ 0)]
  exact (mul_le_of_le_one_right (mul_nonneg (by linarith) (gain_bound u).1)
    (abs_sin_le_one _)).trans
      ((mul_le_of_le_one_right (by linarith) (gain_bound u).2).trans_eq (by ring))

theorem stitch_speed (u : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    dist (stitch u x) (stitch u y) ≤ 12*dist x y := by
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · have h := wiggle_lip.dist_le_mul _ hx _ hy
    rw [NNReal.coe_ofNat,Real.dist_eq] at h
    change dist (4*gain u*wiggle x) (4*gain u*wiggle y) ≤ _
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 4) (gain_bound u).1)]
    linarith [mul_le_mul (gain_bound u).2 h (abs_nonneg _) zero_le_one]
  have h := slide_lip.dist_le_mul x ⟨by linarith [hx.1],hx.2⟩ y ⟨by linarith [hy.1],hy.2⟩
  rw [NNReal.coe_ofNat,slide,slide,abs_of_nonneg hx.1,abs_of_nonneg hy.1,← sq,← sq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)

end Water.Fare
