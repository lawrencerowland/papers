import MountainPasses.Ridge.Saddle.Radius

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

def ramp (v : ℝ) := smoothTransition (4*v-1)/4
def travel (v : ℝ) := ∫ t in (0:ℝ)..v, ramp t
def seam (t : ℝ) := smoothTransition (2-32*t)
def tau (t : ℝ) := 1+t/8
def edge (f : ℝ → ℝ) (h t : ℝ) :=
  (seam t ^ 4 / A f (h/tau t) + (1-seam t ^ 4) / B f h)⁻¹
def Q (f : ℝ → ℝ) (h v : ℝ) :=
  edge f h (1-v) + ramp v*(B f h - edge f h (travel v))

variable {v t h : ℝ} {f : ℝ → ℝ}

theorem ramp_sm : ContDiff ℝ ∞ ramp := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold ramp
  fun_prop

theorem ramp_range (v : ℝ) : ramp v ∈ Icc (0:ℝ) (1/4) :=
  ⟨div_nonneg (smoothTransition.nonneg _) (by norm_num),
    div_le_div_of_nonneg_right (smoothTransition.le_one _) (by norm_num)⟩

theorem ramp_zero (hv : v ≤ 1/4) : ramp v = 0 := by
  rw [ramp,smoothTransition.zero_of_nonpos (by linarith),zero_div]

theorem travel_d (v : ℝ) : HasDerivAt travel (ramp v) v :=
  intervalIntegral.integral_hasDerivAt_right
    (ramp_sm.continuous.intervalIntegrable _ _)
    (ramp_sm.continuous.stronglyMeasurableAtFilter _ _) ramp_sm.continuous.continuousAt

theorem travel_sm : ContDiff ℝ ∞ travel := by
  rw [contDiff_infty_iff_deriv,show deriv travel = ramp from funext fun v => (travel_d v).deriv]
  exact ⟨fun v => (travel_d v).differentiableAt,ramp_sm⟩

theorem travel_nn (v : ℝ) : 0 ≤ travel v := by
  rcases le_total 0 v with hv|hv
  · exact intervalIntegral.integral_nonneg hv fun t _ => (ramp_range t).1
  unfold travel
  have he : EqOn ramp (fun _ => 0) (uIcc 0 v) := by
    rw [uIcc_of_ge hv]
    exact fun _ ht => ramp_zero (ht.2.trans (by norm_num))
  rw [intervalIntegral.integral_congr he]
  simp

theorem travel_done (hv : 3/4 ≤ v) : 1/16 ≤ travel v := by
  have ht := intervalIntegral.integral_mono_interval
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) ≤ 3/4 by norm_num) hv
    (Filter.Eventually.of_forall (fun t => (ramp_range t).1))
    (ramp_sm.continuous.intervalIntegrable 0 v (μ := volume))
  have he : EqOn ramp (fun _ => 1/4) (uIcc (1/2) (3/4)) := by
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 3/4)]
    intro t ht
    rw [ramp,smoothTransition.one_of_one_le (by linarith [ht.1])]
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul] at ht
  exact le_trans (by norm_num) ht

theorem seam_sm : ContDiff ℝ ∞ seam := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold seam
  fun_prop

theorem seam_range (t : ℝ) : seam t ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem tau_sm : ContDiff ℝ ∞ tau := by unfold tau; fun_prop
theorem tau_pos (ht : -8 < t) : 0 < tau t := by unfold tau;linarith

theorem harmonic {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) :
    0 < u/a + (1-u)/b ∧
    (min a b ≤ (u/a+(1-u)/b)⁻¹ ∧ (u/a+(1-u)/b)⁻¹ ≤ max a b) := by
  have lo : 1/(max a b) ≤ u/a + (1-u)/b := by
    have h1 := div_le_div_of_nonneg_left hu.1 ha (le_max_left a b)
    have h2 := div_le_div_of_nonneg_left (sub_nonneg.mpr hu.2) hb (le_max_right a b)
    have h3 := add_le_add h1 h2
    rwa [← add_div, add_sub_cancel] at h3
  have hi : u/a + (1-u)/b ≤ 1/(min a b) := by
    have h1 := div_le_div_of_nonneg_left hu.1 (lt_min ha hb) (min_le_left a b)
    have h2 := div_le_div_of_nonneg_left (sub_nonneg.mpr hu.2) (lt_min ha hb) (min_le_right a b)
    have h3 := add_le_add h1 h2
    rwa [← add_div, add_sub_cancel] at h3
  have hp := (one_div_pos.mpr (lt_max_of_lt_left ha)).trans_le lo
  rw [one_div] at hi lo
  exact ⟨hp,(inv_anti₀ hp hi).trans_eq' (inv_inv _).symm,
    (inv_anti₀ (inv_pos.mpr (lt_max_of_lt_left ha)) lo).trans_eq (inv_inv _)⟩

theorem seam_pow (t) : seam t^4 ∈ Icc (0:ℝ) 1 :=
  ⟨pow_nonneg (seam_range _).1 _,pow_le_one₀ (seam_range _).1 (seam_range _).2⟩

variable (g : FiniteScale f)
include g

theorem edge_control (hh : 0 < h) (ht : -8 < t) :
    0 < seam t^4 / A f (h/tau t) + (1-seam t^4) / B f h ∧
    (min (A f (h/tau t)) (B f h) ≤ edge f h t ∧
      edge f h t ≤ max (A f (h/tau t)) (B f h)) :=
  harmonic (g.A_gauge.pos (div_pos hh (tau_pos ht))) (g.B_gauge.pos hh) (seam_pow t)

theorem edge_pos (hh : 0 < h) (ht : -8 < t) : 0 < edge f h t :=
  inv_pos.mpr (edge_control g hh ht).1

theorem edge_range (hh : 0 < h) (ht : 0 ≤ t) :
    A f (h/tau t) ≤ edge f h t ∧ edge f h t ≤ B f h := by
  have hp : 1 ≤ tau t := by unfold tau; linarith
  have ha := g.A_gauge.strict.monotoneOn (div_pos hh (zero_lt_one.trans_le hp)) hh
    (div_le_self hh.le hp)
  have hb : A f (h/tau t) ≤ B f h := ha.trans (by linarith [g.A_gauge.pos hh,g.B_lower hh])
  simpa only [min_eq_left hb,max_eq_right hb] using
    (edge_control g hh (show -8 < t by linarith)).2

theorem edge_sm (hh : 0 < h) (ht : -8 < t) :
    ContDiffAt ℝ ∞ (Function.uncurry (edge f)) (h,t) := by
  have hr := g.A_gauge.smooth (div_pos hh (tau_pos ht))
  have hm := contDiffAt_fst.div (tau_sm.contDiffAt.comp (h,t) contDiffAt_snd) (tau_pos ht).ne'
  have ha := hr.comp (h,t) hm
  have hb := (g.B_gauge.smooth hh).comp (h,t) contDiffAt_fst
  have hu := (seam_sm.contDiffAt.comp (h,t) contDiffAt_snd).pow 4
  exact ((hu.div ha (g.A_gauge.pos (div_pos hh (tau_pos ht))).ne').add
    ((contDiffAt_const.sub hu).div hb (g.B_gauge.pos hh).ne')).inv (edge_control g hh ht).1.ne'

omit g in
theorem edge_done (ht : 1/16 ≤ t) : edge f h t = B f h := by
  have hz : seam t = 0 := smoothTransition.zero_of_nonpos (by linarith)
  simp [edge,hz]

omit g in
theorem edge_start (ht : t ≤ 1/32) : edge f h t = A f (h/tau t) := by
  have ho : seam t = 1 := smoothTransition.one_of_one_le (by linarith)
  simp [edge,ho]

end MountainPasses.Ridge.Sector
