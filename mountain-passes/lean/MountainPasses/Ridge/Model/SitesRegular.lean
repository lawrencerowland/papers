import MountainPasses.Ridge.Model.Plan

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {w : ℝ → ℝ}

namespace Plan
variable (m : Plan w b)

theorem controlled (z : ℂ) : Controlled w m.F z := by
  rcases m.cases_at z with ⟨j,hj⟩|h
  · have ht := Sector.terrain_controlled m.hw m.finite m.c (m.chart j z)
    have hc := Controlled.comp m.hw ht (Controlled.smooth m.hw (m.chart_sm j).contDiffAt)
    exact (Controlled.comp m.hw (g := fun y => b j+base*m.r^2*y)
      (Controlled.smooth m.hw (by fun_prop)) hc).congr (m.local_eq hj)
  exact (Controlled.smooth m.hw (blank_sm b).contDiffAt).congr (m.elsewhere h)

theorem cont : Continuous m.F := (blank_sm b).continuous.comp m.warp.continuous

theorem smooth (hz : ∀ j : Fin n, z ≠ gap j) : ContDiffAt ℝ ∞ m.F z := by
  rcases m.cases_at z with ⟨j,hj⟩|h
  · have hc := (Sector.terrain_sm m.fit.scale m.c (m.chart_ne j (hz j))).comp z
      (m.chart_sm j).contDiffAt
    exact (contDiffAt_const.add (contDiffAt_const.mul hc)).congr_of_eventuallyEq (m.local_eq hj)
  exact (blank_sm b).contDiffAt.congr_of_eventuallyEq (m.elsewhere h)

theorem local_deriv (hz : z ∈ ball (gap j:ℂ) (3*m.r)) (v : ℂ) :
    fderiv ℝ m.F z v = (base*m.r^2*m.r⁻¹) *
      fderiv ℝ (Sector.terrain (U w) m.c) (m.chart j z) v := by
  have h1 : HasFDerivAt (m.chart j) (m.r⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (gap j:ℂ)).const_smul m.r⁻¹
  have h2 := (Sector.terrain_controlled m.hw m.finite m.c (m.chart j z)).d.hasFDerivAt
  have h3 := (((h2.comp z h1).const_mul (base*m.r^2)).const_add (b j)).fderiv
  rw [(m.local_eq hz).fderiv_eq]
  unfold inner
  erw [h3]
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc]

theorem gap_crit (j : Fin n) : fderiv ℝ m.F (gap j) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [m.local_deriv (j := j) (mem_ball_self (by linarith [m.room.pos])),m.chart_zero,
    (Sector.terrain_origin m.hw m.finite m.c).fderiv,ContinuousLinearMap.zero_apply,mul_zero]

theorem peak_crit (i : Fin (n+1)) : fderiv ℝ m.F (peak i) = 0 :=
  IsLocalMax.fderiv_eq_zero (show IsLocalMax m.F (peak i) from
    Eventually.of_forall fun _ => (blank_le m.low _).trans_eq (m.peak_value i).symm)

theorem coefficient : base*m.r^2*m.r⁻¹ ≠ 0 := by
  have := m.room.pos
  have := base_pos
  positivity

theorem critical (z : ℂ) : fderiv ℝ m.F z = 0 ↔ ∃ v : Mark n, z = mark v := by
  constructor
  · intro hd
    rcases m.cases_at z with ⟨j,hj⟩ | h
    · by_cases he : z = (gap j:ℂ)
      · exact ⟨.inr j,he⟩
      apply False.elim
      apply Sector.terrain_regular m.fit (m.chart_ne j he)
      apply ContinuousLinearMap.ext
      intro v
      have eq := m.local_deriv hj v
      rw [hd,ContinuousLinearMap.zero_apply] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_left m.coefficient
    rw [(m.elsewhere h).fderiv_eq] at hd
    exact blank_crit m.low hd
  rintro ⟨i|j,rfl⟩
  · exact m.peak_crit i
  exact m.gap_crit j

theorem near_axis (hz : z ∈ ball (gap j:ℂ) (3*m.r)) {k : Fin n} (hx : z.re = gap k) :
    k = j := by
  by_contra h
  have hh : dx n ≤ |gap k-gap j| := pin_dist j (.inr k) (by simpa using h)
  rw [← hx] at hh
  linarith [mem_ball.mp hz,m.room.small,m.room.pos,hh.trans (real_distance z (gap j))]

theorem vertical (hx : z.re = gap j) (hz : z ≠ gap j) : fderiv ℝ m.F z Complex.I ≠ 0 := by
  rcases m.cases_at z with ⟨k,hk⟩|h
  · have he := m.near_axis hk hx
    subst k
    rw [m.local_deriv hk]
    exact mul_ne_zero m.coefficient (Sector.terrain_vertical m.fit (m.chart_ne j hz)
      (by simp [chart_apply,hx]))
  rw [(m.elsewhere h).fderiv_eq]
  exact blank_vertical_away m.low hx hz

theorem above_peak (hx : z.re = peak i) : m.F =ᶠ[𝓝 z] blank b := by
  apply m.elsewhere
  intro j
  have hh : dx n ≤ |peak i-gap j| := pin_dist j (.inl i) (by simp)
  rw [← hx] at hh
  exact lt_of_lt_of_le (by linarith [m.room.pos,m.room.small] : 2*m.r < dx n)
    (hh.trans (real_distance _ _))

theorem cap_eq (i : Fin (n+1)) : m.F =ᶠ[𝓝 (peak i:ℂ)] fun z => 1-base*‖z-(peak i:ℂ)‖^2 :=
  (m.above_peak (i := i) rfl).trans (blank_peak _ _)

theorem at_gap (j : Fin n) : m.F =ᶠ[𝓝 (gap j:ℂ)] fun z =>
    b j + (base*m.r^2*m.c)*Sector.S (U w) (m.chart j z) := by
  have hr := m.room.pos
  filter_upwards [ball_mem_nhds (gap j:ℂ) hr] with z hz
  have hh : ‖m.chart j z‖ ≤ 1 := by
    rw [m.chart_norm,div_le_one hr]; exact (mem_ball.mp hz).le
  rw [m.form (j := j) (ball_subset_ball (by linarith : m.r ≤ 3*m.r) hz),inner,
    Sector.terrain_lo hh,mul_assoc (base*m.r^2)]

omit m in
theorem conj_dist (z : ℂ) (a : ℝ) : dist (conj z) (a:ℂ) = dist z (a:ℂ) := by
  simpa only [Complex.conj_ofReal] using Complex.dist_conj_conj z (a:ℂ)

theorem even (z : ℂ) : m.F (conj z) = m.F z := by
  rcases m.cases_at z with ⟨j,hj⟩ | h
  · have hh : conj z ∈ ball (gap j:ℂ) (3*m.r) := by
      rwa [mem_ball,conj_dist]
    have he : m.chart j (conj z) = conj (m.chart j z) := by
      simp [chart_apply,Complex.real_smul]
    rw [m.form hh,m.form hj,inner,inner,he,Sector.terrain_conj]
  have hh (j : Fin n) : 2*m.r < dist (conj z) (gap j:ℂ) := by rw [conj_dist];exact h j
  rw [(m.elsewhere hh).eq_of_nhds,(m.elsewhere h).eq_of_nhds,blank_conj]

theorem top (z : ℂ) : m.F z ≤ 1 := blank_le m.low _

theorem top_iff (z : ℂ) : m.F z = 1 ↔ ∃ i : Fin (n+1), z = (peak i:ℂ) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := blank_full m.low h
    exact ⟨i,m.warp.injective (hi.trans (m.warp_peak i).symm)⟩
  rintro ⟨i,rfl⟩
  exact m.peak_value i

theorem outside (hz : 1/128 ≤ ‖z‖^2) : m.F z = base*(1-‖z‖^2) := by
  rw [F,m.warp_far (by nlinarith [norm_nonneg z])]
  exact blank_far b hz

theorem nonnegative (z : ℂ) : 0 ≤ m.F z ↔ z ∈ disc := by
  rcases m.cases_at z with ⟨j,hj⟩|h
  · have hz := near_small m.room hj
    have ht := near_small m.room (m.warp_inside hj)
    rw [F,blank_nonnegative m.low,Shell.in_disc_iff,Shell.in_disc_iff]
    exact iff_of_true (by nlinarith [norm_nonneg (m.warp z)]) (by nlinarith [norm_nonneg z])
  rw [(m.elsewhere h).eq_of_nhds]
  exact blank_nonnegative m.low _

end Plan
end MountainPasses.Ridge
