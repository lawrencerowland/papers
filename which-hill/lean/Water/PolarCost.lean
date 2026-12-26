import Water.Front
import Water.Slice

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
namespace Water.Down
open MountainPasses

/-! Polar estimate for a dominated function. This function need not be
C¹. On each small ball we have a bound on its *increments* from the
derivative of a different function, the terrain. -/

def stripAt (K : Set ℂ) (u : ℂ → ℝ) (t ε : ℝ) := K ∩ u ⁻¹' ball t ε

variable {K Ω : Set ℂ} {u : ℂ → ℝ} {x : ℂ} {r R L t ε : ℝ}

theorem strip_measurable (hk : IsCompact K) (h : ContinuousOn u K) :
    MeasurableSet (stripAt K u t ε) := by
  have hc := h.preimage_isClosed_of_isClosed hk.isClosed
    (isOpen_ball (x := t) (ε := ε)).isClosed_compl
  have he : stripAt K u t ε = K \ (K ∩ u ⁻¹' (ball t ε)ᶜ) := by
    rw [inter_comm K (u ⁻¹' _),diff_inter_self_eq_diff,preimage_compl,diff_eq,compl_compl]
    rfl
  rw [he]
  exact hk.isClosed.measurableSet.diff hc.measurableSet

theorem arc_length (hr : 0 < r) (he : 0 < ε) (hl : 0 < L) :
    ENNReal.ofReal (2*ε) * ENNReal.ofReal (min (π*r/ε) (1/L)) =
      ENNReal.ofReal r * ENNReal.ofReal (2*min π (ε/(L*r))) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr.le]
  congr 1
  rw [← mul_assoc r,mul_min_of_nonneg _ _ (by positivity),
    mul_min_of_nonneg _ _ (by positivity)]
  congr 1 <;> field_simp

theorem polar_cost_slice (hr : 0 < r) (he : 0 < ε) (hl : 0 < L)
    (hi : sphere x r ⊆ K)
    (hosc : ∀ y ∈ sphere x r, ∀ z ∈ sphere x r, |u y-u z| ≤ L * dist y z)
    (hit : ∃ y ∈ sphere x r, u y = t) :
    ENNReal.ofReal (2*ε) * ENNReal.ofReal (min (π*r/ε) (1/L)) ≤
      ∫⁻ a in Ioo (-π) π, ENNReal.ofReal r *
        (stripAt K u t ε).indicator (1 : ℂ → ℝ≥0∞) (point x r a) := by
  obtain ⟨y,hy,heq⟩ := hit
  obtain ⟨a,rfl⟩ := point_surj hy
  let d := min π (ε/(L*r))
  let g := fun v => ENNReal.ofReal r *
    (stripAt K u t ε).indicator (1 : ℂ → ℝ≥0∞) (point x r v)
  have hp : Function.Periodic g (2*π) := (point_periodic x r).comp
    (fun z => ENNReal.ofReal r * (stripAt K u t ε).indicator (1 : ℂ → ℝ≥0∞) z)
  have hs : ball a d ⊆ Ioo (a-π) (a+π) := by
    rw [← Real.ball_eq_Ioo];exact ball_subset_ball (min_le_left ..)
  have ha (b : ℝ) (hb : b ∈ ball a d) : point x r b ∈ stripAt K u t ε := by
    have hh := point_mem x hr.le b
    refine ⟨hi hh,?_⟩
    change u (point x r b) ∈ ball t ε
    rw [mem_ball,Real.dist_eq,← heq]
    apply lt_of_le_of_lt (hosc _ hh _ hy)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Water.chord x hr a b) hl.le)
    have hd := (lt_div_iff₀ (mul_pos hl hr)).mp (lt_min_iff.mp (mem_ball.mp hb)).2
    rw [Real.dist_eq] at hd
    linarith
  calc
    _ = ENNReal.ofReal r * ENNReal.ofReal (2*d) := arc_length hr he hl
    _ = ∫⁻ _ in ball a d, ENNReal.ofReal r := by rw [setLIntegral_const, Real.volume_ball]
    _ = ∫⁻ v in ball a d, g v := by
      apply setLIntegral_congr_fun measurableSet_ball
      intro v hv
      simp only [g,indicator_of_mem (ha v hv),Pi.one_apply,mul_one]
    _ ≤ ∫⁻ v in Ioo (a-π) (a+π), g v := lintegral_mono_set hs
    _ = _ := angular_shift hp a

variable {σ : ℝ → ℝ} {M : ℝ}

theorem polar_cost (hk : IsCompact K) (h : ContinuousOn u K) (hs : Modulus σ)
    (hr : R ∈ Ioc (0:ℝ) 1) (hb : closedBall x R ⊆ K) (hm : 1 ≤ M)
    (hosc : ∀ r ∈ Ioo (0:ℝ) R, ∀ y ∈ sphere x r, ∀ z ∈ sphere x r,
      |u y-u z| ≤ M * σ r * dist y z)
    (hit : ∀ r ∈ Ioo (0:ℝ) R, ∃ y ∈ sphere x r, u y = t) (he : 0 < ε) :
    (∫ r in (0:ℝ)..R, profile σ M ε r) ≤ density ((volume.restrict K).map u) t ε := by
  have hraw : ENNReal.ofReal (2*ε) * (∫⁻ r in Ioo 0 R, ENNReal.ofReal (profile σ M ε r))
      ≤ volume (stripAt K u t ε) := by
    rw [polar_area x (strip_measurable hk h),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioi_self (a := 0) (b := R)))
    apply setLIntegral_mono' measurableSet_Ioo
    intro r hrr
    have hl := mul_pos (zero_lt_one.trans_le hm) (hs.pos hrr.1 (hrr.2.le.trans hr.2))
    exact polar_cost_slice hrr.1 he hl ((sphere_subset_closedBall.trans
      (closedBall_subset_closedBall hrr.2.le)).trans hb) (hosc r hrr) (hit r hrr)
  have hfin : volume (stripAt K u t ε) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left) hk.measure_lt_top)
  have hreal := ENNReal.toReal_mono hfin hraw
  have hh : 0 < 2*ε := by positivity
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hh.le,mul_comm] at hreal
  rw [density,Measure.real_def,Measure.map_apply_of_aemeasurable
    (h.aemeasurable hk.isClosed.measurableSet) measurableSet_ball,
    Measure.restrict_apply' hk.isClosed.measurableSet,inter_comm,
    hs.profile_eq_lower hr.1 hr.2 hm he,le_div_iff₀ hh]
  exact hreal

end Water.Down
