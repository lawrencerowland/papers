import Missing.Sections

/-! Varying the width continuously fills out the range of a single area
reading near m. The endpoints t = ±∞ are used solely to bracket the value.
Only a compact interval of finite parameters will enter the theorem. -/
noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff
namespace Missing
open Paired.Sard Paired.Layout Metric
namespace Single
variable {x y z m t : ℝ} {p : Plane}

theorem limits {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {S : ι → Set Plane}
    {T : Set Plane} (hS : ∀ i, MeasurableSet (S i)) (hT : MeasurableSet T)
    (hh : ∀ᵐ p ∂ground, ∀ᶠ i in l, (p ∈ S i ↔ p ∈ T)) :
    Tendsto (fun i => ground.real (S i)) l (𝓝 (ground.real T)) := by
  letI := ground_finite
  let F : ι → Plane → ℝ := fun i => (S i).indicator 1
  let f : Plane → ℝ := T.indicator 1
  have hmeas : ∀ᶠ i in l, AEStronglyMeasurable (F i) ground :=
    Eventually.of_forall (fun i => (stronglyMeasurable_const.indicator (hS i)).aestronglyMeasurable)
  have hb : ∀ᶠ i in l, ∀ᵐ p ∂ground, ‖F i p‖ ≤ 1 := by
    exact Eventually.of_forall fun i => Eventually.of_forall fun p => by
      by_cases h : p ∈ S i <;> simp [F,h]
  have ht : ∀ᵐ p ∂ground, Tendsto (fun i => F i p) l (𝓝 (f p)) := by
    filter_upwards [hh] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [hp] with i hi
    by_cases h : p ∈ T
    · simp [F,f,h,hi.mpr h]
    simp [F,f,h,mt hi.mp h]
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun _ : Plane => (1:ℝ)) hmeas hb (integrable_const _) ht
  unfold F f at h
  simpa only [integral_indicator_one (hS _),integral_indicator_one hT] using h

def reading (m t z : ℝ) := ground.real (hill m t ⁻¹' Ioi z)

theorem read_eq (m t z : ℝ) : reading m t z = (Measure.map (hill m t) ground).real (Ioi z) := by
  rw [reading,Measure.real_def,Measure.real_def,Measure.map_apply
    (smooth m t).continuous.measurable measurableSet_Ioi]

private theorem readable (m t z : ℝ) : MeasurableSet (hill m t ⁻¹' Ioi z) :=
  (smooth m t).continuous.measurable measurableSet_Ioi

private theorem stable {ι : Type} {l : Filter ι} {F G : ι → ℝ}
    (hF : Tendsto F l (𝓝 x)) (hG : Tendsto G l (𝓝 y)) (he : y ≠ x) :
    ∀ᶠ i in l, F i < G i ↔ x < y := by
  rcases lt_or_gt_of_ne he with h|h
  · filter_upwards [hG.eventually_lt hF h] with i hi
    exact iff_of_false hi.not_gt h.not_gt
  filter_upwards [hF.eventually_lt hG h] with i hi
  exact iff_of_true hi h

theorem read_continuous (hm : m ∈ Ioo (0:ℝ) 800) (hz : 0 < z) :
    Continuous (fun t => reading m t z) := by
  rw [continuous_iff_continuousAt]
  intro a
  refine limits (S := fun b => hill m b ⁻¹' Ioi z) (T := hill m a ⁻¹' Ioi z)
    (fun b => readable _ _ _) (readable _ _ _) ?_
  filter_upwards [level_null hm a hz] with p hp
  have hc : Continuous (fun b => hill m b p) :=
    (joint m).continuous.comp (f := fun t : ℝ => (t,p)) (continuous_id.prodMk continuous_const)
  exact stable tendsto_const_nhds (hc.tendsto a) hp

theorem level_continuous (hm : m ∈ Ioo (0:ℝ) 800) (t z : ℝ) :
    ContinuousAt (reading m t) z := by
  refine limits (S := fun b => hill m t ⁻¹' Ioi b) (T := hill m t ⁻¹' Ioi z)
    (fun _ => readable _ _ _) (readable _ _ _) ?_
  have hn : ∀ᵐ p ∂ground, hill m t p ≠ z := by
    rcases lt_or_ge 0 z with h|h
    · exact level_null hm t h
    filter_upwards [almost_inner] with p hp
    exact (h.trans_lt (positive hm t hp.1)).ne'
  filter_upwards [hn] with p hp
  exact stable tendsto_id tendsto_const_nhds hp

theorem narrow (hm : m ∈ Ioo (0:ℝ) 800) :
    Tendsto (fun t => reading m t m) atBot (𝓝 0) := by
  have hf : ground.real ∅ = 0 := by simp
  rw [← hf]
  refine limits (S := fun t => hill m t ⁻¹' Ioi m) (T := ∅)
    (fun _ => readable _ _ _) MeasurableSet.empty ?_
  filter_upwards [off_track] with p hp
  have hd := neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hp))
  have he := tendsto_exp_atBot.comp
    ((tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).atTop_mul_const_of_neg hd)
  have h₀ : Tendsto (fun t => 800*fall t p.1 p.2) atBot (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,fall] using he.const_mul (800:ℝ)
  filter_upwards [h₀.eventually (gt_mem_nhds hm.1)] with t ht
  refine iff_of_false ?_ (notMem_empty _)
  change ¬ m < hill m t p
  have hflank := mul_le_one₀ (flank_le t p.1) (flank_nonneg t p.2) (flank_le t p.2)
  have hs := (mul_le_of_le_one_left (hm.1.trans_le (spine_min hm p.1)).le hflank).trans
    (spine_max hm _)
  exact ((mul_le_mul_of_nonneg_right hs (show 0 ≤ fall t p.1 p.2 from
    (exp_pos _).le)).trans_lt ht).not_gt

private theorem wide_flank (hx : x ∈ Ioo (-2:ℝ) 2) :
    ∀ᶠ t : ℝ in atTop, flank t x = 1 := by
  have hp : 0 < 4-x^2 := by nlinarith [hx.1,hx.2]
  filter_upwards [(tendsto_exp_atTop.atTop_mul_const hp).eventually
    (eventually_ge_atTop (1:ℝ))] with t ht
  apply smoothTransition.one_of_one_le
  change 1 ≤ exp t * (4-x^2) at ht
  linarith

theorem wide (hm : m ∈ Ioo (0:ℝ) 800) :
    Tendsto (fun t => reading m t m) atTop (𝓝 (ground.real univ)) := by
  refine limits (S := fun t => hill m t ⁻¹' Ioi m) (T := univ)
    (fun _ => readable _ _ _) MeasurableSet.univ ?_
  filter_upwards [almost_inner] with p hp
  have he := ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const
    (-((p.2-track p.1)^2))).rexp
  have hh : Tendsto (fun t => spine m p.1 * fall t p.1 p.2) atTop (𝓝 (spine m p.1)) := by
    simpa only [Function.comp_def,zero_mul,exp_zero,mul_one,fall] using he.const_mul (spine m p.1)
  filter_upwards [wide_flank hp.1.1,wide_flank hp.1.2,
    hh.eventually (lt_mem_nhds (spine_strict hm hp.2))] with t ha hb ht
  refine iff_of_true ?_ (mem_univ _)
  change m < hill m t p
  rwa [hill,ha,hb,one_mul,one_mul]

end Single
end Missing
