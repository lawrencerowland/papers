import Water.Outside

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
namespace Model
open MountainPasses

/-! The universal factor four is attained in the divergent regime. -/

variable {ω : ℝ → ℝ} {ρ ε : ℝ} (h : Modulus ω)
include h

theorem volume_bound (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (he : primitive ω ρ = ε) (he' : ε ≤ 1/256) :
    volume (band (terrain ω) 0 ε) ≤ ENNReal.ofReal (400*ε + 8*ε*J ω ρ) := by
  have hε := (h.primitive_pos hρ hρ').trans_eq he
  have hj : 0 ≤ J ω ρ := intervalIntegral.integral_nonneg hρ' (fun _ ht =>
    div_nonneg zero_le_one (h.pos (hρ.trans_le ht.1) ht.2).le)
  have hb : MeasurableSet (box ε) := measurableSet_Icc.prod measurableSet_Icc
  have hs : MeasurableSet (strip ω ρ ε) := strip_meas h
  have hm := (hb.union (hs.union (hs.preimage measurable_swap))).union
    ((far_meas (X_c1 h).continuous (Y_c1 h).continuous (r := 1/16) (ε := ε)).union
      ((far_meas (Y_c1 h).continuous (X_c1 h).continuous
        (r := 3/8) (ε := ε)).preimage measurable_swap))
  have hl := strip_volume h hρ hρ' hε
  have hls : volume (Prod.swap ⁻¹' strip ω ρ ε) ≤ ENNReal.ofReal (4*ε*J ω ρ) :=
    (swap_volume hs).trans_le hl
  have hfx : volume (Prod.swap ⁻¹' far (Y ω) (X ω) (3/8) ε) ≤ ENNReal.ofReal (128*ε) :=
    (swap_volume (far_meas (Y_c1 h).continuous (X_c1 h).continuous)).trans_le (far_X h hε)
  refine (measure_mono (cover h hρ hρ' he he')).trans ?_
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet]
  refine (measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add (box_volume hε).le
      ((measure_union_le _ _).trans (add_le_add hl hls))))
    ((measure_union_le _ _).trans (add_le_add (far_Y h hε) hfx))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem upper (he : 0 < ε) (he' : ε ≤ 1/256) :
    density (law (terrain ω)) 0 ε ≤ 4/π * J ω (radius ω ε) + 200/π := by
  obtain ⟨hρ,heq⟩ := h.radius_spec he (lt_of_le_of_lt he' (by linarith [h.half_le]))
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (volume_bound h hρ.1 hρ.2.le heq he')
  have hj : 0 ≤ J ω (radius ω ε) := intervalIntegral.integral_nonneg hρ.2.le (fun _ ht =>
    div_nonneg zero_le_one (h.pos (hρ.1.trans_le ht.1) ht.2).le)
  rw [ENNReal.toReal_ofReal (by positivity)] at hl
  rw [density_area (budget h).cont]
  have hp := Real.pi_pos
  field_simp
  linarith

theorem lower : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    4/π * (J ω (radius ω ε) - Real.log 1024) ≤ density (law (terrain ω)) 0 ε := by
  filter_upwards [Ioo_mem_nhdsGT (h.primitive_pos one_pos le_rfl),
    h.radius_tendsto.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/1024))]
    with ε he hr
  have hl := additive_band (budget h) h one_pos (interior_pass h) (room h)
    (by norm_num) he.1 (by rw [div_one]; exact he.2)
    (by rw [div_one]; linarith [hr.2])
  norm_num at hl
  exact hl

theorem optimal (hdiv : osgood ω = ⊤) :
    Tendsto (fun ε => density (law (terrain ω)) 0 ε / J ω (radius ω ε))
      (𝓝[>] 0) (𝓝 (4/π)) := by
  have ht : Tendsto (fun ε => J ω (radius ω ε)) (𝓝[>] 0) atTop :=
    h.osgood_tendsto hdiv one_pos le_rfl
  have h1 := (tendsto_const_nhds (x := 4/π)).sub
    (ht.const_div_atTop (4/π * Real.log 1024))
  have h2 := (tendsto_const_nhds (x := 4/π)).add (ht.const_div_atTop (200/π))
  rw [sub_zero] at h1
  rw [add_zero] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · filter_upwards [lower h,ht.eventually (eventually_gt_atTop 0)] with ε hl hj

    rw [le_div_iff₀ hj,sub_mul,div_mul_cancel₀ _ hj.ne']
    linarith
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/256),
    ht.eventually (eventually_gt_atTop 0)] with ε he hj

  rw [div_le_iff₀ hj,add_mul,div_mul_cancel₀ _ hj.ne']
  exact upper h he.1 he.2.le

end Model
end Water
