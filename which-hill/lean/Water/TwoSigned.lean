import Water.TangentPair

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! The same coordinate difference cannot be too small on a
sufficiently short arc. This proves two signed coordinates suffice
on the full interval [99,100], including its two flat endpoints. -/

theorem angular_bound (hx : wave k u = wave k v)
    (hb : k*(v-u) ∈ Ioc (0:ℝ) 1) :
    |wave k u| * (k*(v-u)/2) ≤ |across k v-across k u| := by
  have hc : wave k u * sin (k*(v-u)) =
      (across k u-across k v)*(sin (k*u)*sin (k*v)) := by
    rw [mul_sub k v u,sin_sub]
    unfold wave at hx ⊢
    unfold across
    linear_combination -(cos (k*v)*sin (k*u))*hx
  have hl := half_sine hb
  have hp : 0 < sin (k*(v-u)) := by linarith [hb.1]
  apply (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans
  rw [← abs_of_pos hp,← abs_mul,hc,abs_mul,abs_sub_comm (across k u)]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sin_le_one _)

theorem signed_pair (hg : FineGrid k d)
    (hu : u ∈ Icc (99:ℝ) 100) (hv : v ∈ Icc (99:ℝ) 100)
    (he : u < v) (hx : wave k u = wave k v) (hy : wave (k+d) u = wave (k+d) v) : False := by
  have hp := hg.pos
  have hh : d ∈ Ioo (0:ℝ) (1/10000) := ⟨hp,by linarith [hg.tiny]⟩
  obtain ⟨ht,hd⟩ := right_angle hu hv he hh hx hy
  have hx' : 0 < |wave k u| := pos_of_mul_pos_left
    ((abs_nonneg _).trans_lt (ht.trans_le hd)) (by positivity)
  have hb : |across k v| ≤ 400*d := by
    have hw : |wave k u| ≤ 2 := by linarith [wave_est k u,(Thread.gain_bound u).2]
    linarith [mul_le_mul_of_nonneg_right hw hp.le]
  have hn : k*(v-u) < 1 := by
    by_contra! h
    have hw := hg.away u hu v hv h
    rw [← circle_wave k u,← circle_wave k v,← hx] at hw
    nlinarith [abs_nonneg (across k v),sq_abs (across k v),sq_nonneg (across k u)]
  have hl := angular_bound hx ⟨mul_pos (by linarith [hg.big]) (sub_pos.mpr he),hn.le⟩
  have hs := difference_bound hu hv he hh hx hy (ht.le.trans hd)
  have hg' : 400*d < k/2 := by linarith [hg.big,hg.tiny]
  linarith [mul_lt_mul_of_pos_left hg' (mul_pos hx' (sub_pos.mpr he))]

end Water.Track
