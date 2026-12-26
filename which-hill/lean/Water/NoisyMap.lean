import Water.SumAlone

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! An arbitrarily accurate complete report can fail, even with
the same genuine change given exactly. Use two nearby settings on
opposite sides of the critical one, and its own map as the report. -/

theorem near_time (c : ℝ) (n : ℕ) (hd : 0 < d) :
    ∀ᶠ t in 𝓝 c, Movie.near n d (film t) (film c) := by
  obtain ⟨a,ha,h⟩ := from_smooth (G := fun r => film (c+r))
    (in_motion.comp (show ContDiff ℝ ∞ (fun p : Movie.Domain => (c+p.1,p.2)) by fun_prop)) n hd
  obtain ⟨b,hb,g⟩ := from_smooth (G := fun r => film (c-r))
    (in_motion.comp (show ContDiff ℝ ∞ (fun p : Movie.Domain => (c-p.1,p.2)) by fun_prop)) n hd
  filter_upwards [Ioo_mem_nhds (by linarith : c-b < c) (by linarith : c < c+a)] with t ht
  rcases lt_trichotomy t c with h₁|h₁|h₁
  · simpa only [sub_sub_cancel,sub_zero] using g (c-t) ⟨by linarith,by linarith [ht.1]⟩
  · subst t
    intro p _
    simp [hd]
  simpa only [add_sub_cancel,add_sub_cancel_left,add_zero] using
    h (t-c) ⟨by linarith,by linarith [ht.2]⟩

def sampleTime (u : ℝ) := (arcsin ((2*u-197)/3) + 2*π)⁻¹

theorem regular_time : Continuous sampleTime := by
  have h (u : ℝ) : arcsin ((2*u-197)/3) + 2*π ≠ 0 :=
    ne_of_gt (by linarith [neg_pi_div_two_le_arcsin ((2*u-197)/3),pi_pos])
  exact ((continuous_arcsin.comp (by fun_prop : Continuous (fun u : ℝ => (2*u-197)/3))).add
    continuous_const).inv₀ h

theorem sample_index (hu : u ∈ Icc (97:ℝ) 100) :
    fixedRow⁻¹ < sampleTime u ∧ Compass.index (sampleTime u) = u := by
  let s := (2*u-197)/3
  have hr : 0 < arcsin s+2*π := by linarith [neg_pi_div_two_le_arcsin s,pi_pos]
  refine ⟨(inv_lt_inv₀ (by linarith [fixed_bounds.1]) hr).mpr
    (by unfold fixedRow;linarith [arcsin_le_pi_div_two s,pi_pos]),?_⟩
  rw [Compass.index,if_pos (show 0 < sampleTime u from inv_pos.mpr hr),Movie.setting,sampleTime,inv_inv,sin_add_two_pi,
    sin_arcsin (by linarith [hu.1]) (by linarith [hu.2])]
  unfold Movie.dial;ring

theorem stable_first :
    ∀ᶠ u in 𝓝 (199/2:ℝ), Compass.index (sampleTime u) = u ∧
      film (sampleTime u) fixedPoint = fixedValue := by
  have hh : Continuous (fun u => waveAt u fixedRow) := by unfold waveAt Thread.gain;fun_prop
  have he : 1/32 < waveAt (199/2) fixedRow := by
    rw [waveAt,Thread.half_gain,show fixedRow*(199/2) = π/2 + (2139:ℕ)*(2*π) by
      unfold fixedRow;push_cast;ring,sin_add_nat_mul_two_pi,sin_pi_div_two]
    norm_num
  filter_upwards [hh.continuousAt.eventually (lt_mem_nhds he),
    Ioo_mem_nhds (by norm_num : (99:ℝ)<199/2) (by norm_num : (199/2:ℝ)<100)] with u hl hu
  change 1/32 < waveAt u fixedRow at hl
  obtain ⟨ht,hi⟩ := sample_index (show u ∈ Icc (97:ℝ) 100 by
    exact ⟨by linarith [hu.1],hu.2.le⟩)
  refine ⟨hi,?_⟩
  rw [Compass.full (p := fixedPoint) ht (lt_trans (inv_pos.mpr (by linarith [fixed_bounds.1])) ht),
    hi,fixedPoint,height_near u fixed_bounds.1 (by norm_num : |(-1/32:ℝ)| ≤ 1/8),
    high_wave hu.1.le fixed_bounds.1]
  have hz : bump (-1/32-waveAt u fixedRow) = 0 := by
    by_contra hn
    linarith [(abs_lt.mp (bump_in hn)).1]
  rw [hz,mul_zero,add_zero]
  rfl


theorem map_can_fail :
    ∃ p ∈ frame, ∃ z < reference p, ∃ t : ℝ,
      film t p = z ∧ Compass.index t = 199/2 ∧
      ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ a b : ℝ,
        film a p = z ∧ film b p = z ∧
        Compass.index a < 199/2 ∧ 199/2 < Compass.index b ∧
        Thread.finiteAt (film a) 400 ∧ 400 ∉ floors (film b) ∧
        Movie.near n ε (film a) (film t) ∧ Movie.near n ε (film b) (film t) := by
  obtain ⟨hi,he⟩ := stable_first.self_of_nhds
  refine ⟨fixedPoint,fixed_change.1,fixedValue,fixed_change.2,_,he,hi,fun n ε heps => ?_⟩
  have hh : ∀ᶠ u in 𝓝 (199/2:ℝ),
      Movie.near n ε (film (sampleTime u)) (film (sampleTime (199/2))) :=
    regular_time.continuousAt.eventually (near_time _ n heps)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (stable_first.and hh)
  let x := min (r/2) 1
  have hx : 0 < x := lt_min (half_pos hr) zero_lt_one
  have hl : x < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hu : x ≤ 1 := min_le_right _ _
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h (y := 199/2-x)
    (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)
  obtain ⟨⟨h₄,h₅⟩,h₆⟩ := h (y := 199/2+x)
    (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)
  refine ⟨_,_,h₂,h₅,?_,?_,?_,?_,h₃,h₆⟩
  · linarith
  · linarith
  · rw [(tells _).2,h₁];constructor <;> linarith
  rw [(tells _).1,h₄];linarith

end Water.Track
