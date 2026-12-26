import Water.Curvature

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Echo
open Paired Paired.Sard

open Last Thread

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

/-! The walker cannot improve the limiting test by approaching the
bar off centre. Reflect a phase in both axes and use log concavity. -/

theorem derivative_profile (u c t : ℝ) :
    HasDerivAt (profile u c) (profile u c t *
        (radius u * cos t * logSlope (c-radius u*sin t) - 1/(4*u))) t := by
  have h₁ := ((hasDerivAt_id' t).neg.div_const (4*u)).exp
  have h₂ := ((hasDerivAt_sin t).const_mul (radius u)).const_sub c
  have h₃ := (derivative_bump _).comp t h₂
  convert h₁.fun_mul h₃ using 1
  simp [profile,osc]
  ring

theorem monotone_criterion (u c : ℝ) :
    Antitone (profile u c) ↔
      ∀ t, deriv (profile u c) t ≤ 0 :=
  ⟨fun h _ => h.deriv_nonpos,
    fun h => antitone_of_deriv_nonpos (fun t => (derivative_profile u c t).differentiableAt) h⟩

theorem positive_sample (ha : radius u ∈ Ioo (0:ℝ) (1/16)) (hc : |c| ≤ 1/16)
    (hh : Antitone (profile u c)) (t : ℝ) : 0 < profile u c t := by
  have h : ∃ a : ℝ, |c-radius u*sin a| < 1/16 := by
    have he := abs_le.mp hc
    rcases le_total 0 c with h|h
    · exact ⟨π/2,by rw [sin_pi_div_two,mul_one,abs_lt];constructor <;> linarith [ha.1,ha.2,he.2]⟩
    exact ⟨-(π/2),by rw [sin_neg,sin_pi_div_two,abs_lt];constructor <;> linarith [ha.1,ha.2,he.1]⟩
  obtain ⟨s,hs⟩ := h
  obtain ⟨n,hn⟩ := ((phase_large s).eventually (eventually_ge_atTop t)).exists
  refine lt_of_lt_of_le ?_ (hh hn)
  rw [profile,osc,sin_add_nat_mul_two_pi]
  exact mul_pos (exp_pos _) (positive_bump hs)

theorem derivative_bound (ha : radius u ∈ Ioo (0:ℝ) (1/16)) (hc : |c| ≤ 1/16)
    (hh : Antitone (profile u c)) (t : ℝ) :
    radius u * |cos t| * logSlope |c-radius u*sin t| ≤ 1/(4*u) := by
  have ht (s : ℝ) : radius u * cos s * logSlope (c-radius u*sin s) ≤ 1/(4*u) := by
    have he := (monotone_criterion _ _).mp hh s
    rw [(derivative_profile _ _ _).deriv] at he
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right he (positive_sample ha hc hh s))
  have h := ht (π-t)
  rw [sin_pi_sub,cos_pi_sub] at h
  have hv : |radius u*cos t*logSlope (c-radius u*sin t)| ≤ 1/(4*u) :=
    abs_le.mpr ⟨by linarith,ht _⟩
  rwa [abs_mul,abs_mul,abs_of_pos ha.1,logSlope_abs] at hv

theorem sample_range (ha : radius u ∈ Ioo (0:ℝ) (1/16)) (hc : |c| ≤ 1/16)
    (hh : Antitone (profile u c)) (t : ℝ) :
    |c-radius u*sin t| < 1/16 := by
  apply bump_in
  intro he
  have hp := positive_sample ha hc hh t
  rw [profile,osc,he,mul_zero] at hp
  exact lt_irrefl _ hp

def test (u : ℝ) : Prop :=
  ∀ t : ℝ, radius u * |cos t| * logSlope (radius u*|sin t|) ≤ 1/(4*u)

theorem centred_test (ha : radius u ∈ Ioo (0:ℝ) (1/16)) (hc : |c| ≤ 1/16)
    (hh : Antitone (profile u c)) : test u := by
  intro t
  have he : ∃ s, |cos s| = |cos t| ∧ radius u*|sin t| ≤ |c-radius u*sin s| := by
    rw [show radius u*|sin t| = |radius u*sin t| by rw [abs_mul,abs_of_pos ha.1]]
    rcases le_total |radius u*sin t| |c-radius u*sin t| with h|h
    · exact ⟨t,rfl,h⟩
    refine ⟨-t,by rw [cos_neg],?_⟩
    rw [sin_neg]
    have hl := abs_add_le (-(c-radius u*sin t)) (c-radius u * -sin t)
    rw [abs_neg,show -(c-radius u*sin t)+(c-radius u * -sin t)=2*(radius u*sin t) by ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hl
    linarith
  obtain ⟨s,hs,hsl⟩ := he
  rw [← hs]
  exact (mul_le_mul_of_nonneg_left
    (logSlope_mono (mul_nonneg ha.1.le (abs_nonneg _)) hsl (sample_range ha hc hh s))
      (mul_nonneg ha.1.le (abs_nonneg _))).trans (derivative_bound ha hc hh s)

theorem test_profile (h : test u) : Antitone (profile u 0) := by
  apply (monotone_criterion _ _).mpr
  intro t
  rw [(derivative_profile _ _ _).deriv]
  refine mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (exp_pos _).le (bump_bound _).1) (sub_nonpos.mpr ?_)
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,zero_sub,logSlope_neg,abs_neg,logSlope_abs,
    abs_mul,abs_of_nonneg (radius_box _).1]
  exact h t


theorem feasible_test (hu : 99 ≤ u) (hf : feasible (terrain u) 400) :
    radius u < 1/16 ∧ test u := by
  have ha : gain u < 63/128 := lt_of_not_ge fun h => no_optimum h hf
  have hb : radius u < 1/16 := by unfold radius;linarith
  refine ⟨hb,?_⟩
  have hp : 0 < u := by linarith
  rcases (radius_box u).1.eq_or_lt with h|h
  · intro t
    rw [← h,zero_mul,zero_mul]
    positivity
  obtain ⟨c,hc,hh⟩ := necessary hp hf
  exact centred_test ⟨h,hb⟩ hc hh

theorem feasibility (hu : 99 ≤ u) :
    feasible (terrain u) 400 ↔ radius u < 1/16 ∧ test u := by
  refine ⟨feasible_test hu,fun h => optimum_feasible ?_⟩
  exact sufficient (by linarith) h.1 (test_profile h.2)

theorem smooth_follows (hu : 99 ≤ u) (h : feasible (terrain u) 400) : optimum (terrain u) :=
  sufficient (by linarith) (feasible_test hu h).1 (test_profile (feasible_test hu h).2)

theorem criterion (hu : 99 ≤ u) :
    feasible (terrain u) 400 ↔ u < 199/2 ∧ Antitone (profile u 0) := by
  constructor
  · intro h
    obtain ⟨ha,ht⟩ := feasible_test hu h
    unfold radius at ha
    exact ⟨(dial_lt u).mp (by linarith),test_profile ht⟩
  rintro ⟨ha,ht⟩
  exact optimum_feasible (sufficient (by linarith) (by
    unfold radius;linarith [(dial_lt u).mpr ha]) ht)

end Water.Echo
