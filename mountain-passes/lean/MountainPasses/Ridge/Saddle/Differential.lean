import MountainPasses.Ridge.Saddle.Axial

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

variable {z : ℂ}

theorem slope_jets (g : FiniteScale f) :
    BoundedJets (fun i : Slope => Jet.shift 0 (f ‖i.val‖)⁻¹ ∘ S f ∘ Jet.shift i.val ‖i.val‖) := by
  have hm (i : Slope) := mem_flank i.property.1 i.property.2
  have hn (i : Slope) := unit_norm i.property.1
  have hu := BoundedJets.const (E := ℂ) (a := fun i : Slope => unit i.val) (C := 1)
    (fun i => (hn i).le)
  have ha := hu.add BoundedJets.var
  have hs := ha.onCompact flank_compact side_sm (fun i => by rw [add_zero]; exact hm i)
  have hr := ha.onCompact (isCompact_sphere (0:ℂ) 1) (f := fun x => ‖x‖)
    (fun x hx => contDiffAt_id.norm ℝ (by
      change x ≠ 0; intro h; simp [h] at hx)) (fun i => by rw [add_zero]; exact (hm i).1)
  have hq := hr.gauge g.toGauge (t := fun i => ‖i.val‖)
    (fun i => norm_pos_iff.mpr i.property.1) (fun i => by rw [add_zero];exact hn i)
  apply (hq.mul hs).congr
  intro i
  let z := i.val
  have hz : z ≠ 0 := i.property.1
  have hp := norm_pos_iff.mpr hz
  have ht : 31/32 < angle z := by linarith [show 1 ≤ angle z from i.property.2]
  have he (y : ℂ) : z+‖z‖ • y = ‖z‖ • (unit z+y) := by
    rw [unit,smul_add,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have hc : Tendsto (fun y : ℂ => z+‖z‖ • y) (𝓝 0) (𝓝 z) := by
    simpa using (show Continuous (fun y : ℂ => z+‖z‖ • y) by fun_prop).continuousAt
      (x := 0) |>.tendsto
  filter_upwards [hc.eventually (eventually_ne_nhds hz),hc.eventually
    ((angle_cont hz).eventually (lt_mem_nhds ht))] with y hy ht'
  change 0 + (f ‖z‖)⁻¹ • S f (z+‖z‖ • y) = _
  rw [S_flank g hy ht',he,norm_smul,Real.norm_of_nonneg hp.le,smul_eq_mul,zero_add,
    side,direction_smul hp.ne',side]
  change _ = f (‖z‖ * ‖unit z+y‖) / f ‖z‖ * _
  ring

theorem axis_scaled (g : FiniteScale f) :
    BoundedJets (fun i : Axis =>
      Jet.shift (-1) (S f i.val)⁻¹ ∘ S f ∘ Jet.shift i.val (‖i.val‖*width f i.val)) := by
  apply (axial_jets g).congr
  intro i
  filter_upwards with y
  simp only [Jet.shift,Function.comp_apply,smul_eq_mul,normal]
  ring

theorem undo_scale {p : ℂ → ℝ} {z : ℂ} (hp : ContDiffAt ℝ ∞ p z) {b C c r a L : ℝ}
    (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 2) (hb : b ≠ 0)
    (hl : |b| ≤ 2*L*a^2) (hL : 0 < L)
    (hj : Jet (Jet.shift c b⁻¹ ∘ p ∘ Jet.shift z (r*a)) 0 C) :
    r * ‖fderiv ℝ p z‖ ≤ 4*C*L ∧
    r^2 * ‖fderiv ℝ (fderiv ℝ p) z‖ ≤ 4*C*L := by
  have hC := hj.nonneg
  have h0 := abs_pos.mpr hb
  have h1 (v : ℂ) : ‖fderiv ℝ p z v‖ ≤ (4*C*L/r) * ‖v‖ := by
    have h := hj.first v
    rw [(Jet.change hp c (r*a) b⁻¹ v v).1,norm_smul,Real.norm_eq_abs,abs_mul,abs_inv,
      abs_of_pos (mul_pos hr ha)] at h
    rw [← div_eq_inv_mul,div_mul_eq_mul_div,div_le_iff₀ h0] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    apply le_of_mul_le_mul_left _ ha
    calc
      _ = r*a * ‖fderiv ℝ p z v‖ := by ring
      _ ≤ C*‖v‖*(2*L*a^2) := h.trans (by gcongr)
      _ = a*(2*C*L*‖v‖)*a := by ring
      _ ≤ a*(2*C*L*‖v‖)*2 := by gcongr
      _ = _ := by ring
  have h2 (v w : ℂ) : ‖fderiv ℝ (fderiv ℝ p) z v w‖ ≤ (4*C*L/r^2)*‖v‖*‖w‖ := by
    have h := hj.second v w
    rw [(Jet.change hp c (r*a) b⁻¹ v w).2,norm_smul,Real.norm_eq_abs,abs_mul,abs_inv,
      abs_of_pos (sq_pos_of_pos (mul_pos hr ha))] at h
    rw [← div_eq_inv_mul,div_mul_eq_mul_div,div_le_iff₀ h0] at h
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hr)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    calc
      _ = (r*a)^2*‖fderiv ℝ (fderiv ℝ p) z v w‖ := by ring
      _ ≤ C*‖v‖*‖w‖*(2*L*a^2) := h.trans (by gcongr)
      _ = a^2*(2*C*L*‖v‖*‖w‖) := by ring
      _ ≤ _ := by gcongr; norm_num
  constructor
  · rw [mul_comm,← le_div_iff₀ hr]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) h1
  rw [mul_comm,← le_div_iff₀ (sq_pos_of_pos hr)]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (fun v => ContinuousLinearMap.opNorm_le_bound _ (by positivity) (h2 v))

/-- Both angular regimes yield the same scale bounds, including through
the zero rays and the joins between the formulas. -/
theorem saddle_derivatives (g : FiniteScale f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, z ≠ 0 →
      ‖z‖ * ‖fderiv ℝ (S f) z‖ ≤ C*f ‖z‖ ∧
      ‖z‖^2 * ‖fderiv ℝ (fderiv ℝ (S f)) z‖ ≤ C*f ‖z‖ := by
  obtain ⟨a,ha,ha'⟩ := axis_scaled g
  obtain ⟨b,hb,hb'⟩ := slope_jets g
  refine ⟨4 * max a b,by linarith [le_max_left a b],fun z hz => ?_⟩
  have hp := norm_pos_iff.mpr hz
  have hf := g.pos hp
  rcases le_total (angle z) 1 with ht|ht
  · have hn := (axis_eq g ⟨z,hz,ht⟩).1
    have hw := width_control g hz hn
    exact undo_scale (S_sm g hz) hp hw.1 hw.2.1 (abs_pos.mp hn) hw.2.2.2 hf
      ((ha' ⟨z,hz,ht⟩).mono (le_max_left a b))
  have H : Jet (Jet.shift 0 (f ‖z‖)⁻¹ ∘ S f ∘ Jet.shift z (‖z‖*1)) 0 (max a b) := by
    rw [mul_one]
    exact (hb' ⟨z,hz,ht⟩).mono (le_max_right a b)
  exact undo_scale (S_sm g hz) hp one_pos (by norm_num) hf.ne'
    (by rw [abs_of_pos hf]; linarith) hf H

end MountainPasses.Ridge.Sector
