import Missing.Area
import Missing.Contact

/-! The unequal-band test, for exactly the area law and pass definition of
Two summits, §8. Use Paired.neighbourhood_choices for local smoothness. -/

noncomputable section

open Filter MeasureTheory Set Topology Metric MountainPasses
open scoped ContDiff Real ENNReal

namespace Missing

open Paired Paired.Sard

variable {g : Plane → ℝ} {s L : ℝ} {μ : Measure ℝ}

private theorem transfer (h : Admissible g) (hp : 0 < s) {u v u' v' A : ℝ}
    (hu : s/2 ≤ u) (hu' : u' ≤ u) (hv' : v ≤ v') (hA : 0 ≤ A)
    (hl : ENNReal.ofReal A ≤ volume (disc ∩ lifted s g ⁻¹' Ioo u v)) :
    A ≤ (Measure.map g ground).real (Ioo u' v') := by
  have hm : MeasurableSet (frame ∩ g ⁻¹' Ioo u' v') :=
    measurableSet_Icc.inter (h.smooth.continuous.measurable measurableSet_Ioo)
  have ht : volume (disc ∩ lifted s g ⁻¹' Ioo u v) ≤
      ENNReal.ofReal (1/16) * volume (frame ∩ g ⁻¹' Ioo u' v') := by
    rw [← grow_area hm]
    apply measure_mono
    rintro z ⟨_, hz⟩
    change lifted s g z ∈ Ioo u v at hz
    have h1 : s/2 ≤ lifted s g z := hu.trans hz.1.le
    obtain ⟨hx,hg⟩ := lifted_above h ((half_pos hp).trans_le h1)
    have he' : lifted s g z = g (growSq z) := trim_high hp hx (h1.trans hg)
    refine ⟨hx,?_⟩
    change g (growSq z) ∈ Ioo u' v'
    rw [← he']
    exact ⟨hu'.trans_lt hz.1,hz.2.trans_le hv'⟩
  have hx : volume (frame ∩ g ⁻¹' Ioo u' v') ≠ ⊤ :=
    ne_top_of_le_ne_top frame_compact.measure_ne_top (measure_mono inter_subset_left)
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)
    (hl.trans ht)
  rw [ENNReal.toReal_ofReal hA,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at hh
  rw [Measure.real_def, Measure.map_apply h.smooth.continuous.measurable measurableSet_Ioo,
    ground, square_eq, Measure.restrict_apply' (show MeasurableSet frame from measurableSet_Icc),
    inter_comm]
  linarith

/-- The multiplier and small-width threshold can be chosen before the
terrain, provided only that the entire Hessian has one common bound
and the pass is kept away from both endpoint heights. -/
theorem uniform_bands {d K : ℝ} (hd : 0 < d) (hK : 0 < K) (hL : 0 < L) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ f : Plane → ℝ, Admissible f → bounded f K →
        ∀ t : ℝ, 2*d ≤ t → t ≤ 800-d → bestPass f = t →
          L*ε ≤ (Measure.map f ground).real (Ioo (t-ε) (t+C*ε^2)) ∧
          L*ε ≤ (Measure.map f ground).real (Ioo (t-C*ε^2) (t+ε)) := by
  obtain ⟨R,hR,hR',hu⟩ := common_contact hd hK
  obtain ⟨B,hB,hb⟩ := disc_bound (scaleRate_pos hK) hR hR' hL
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, B * ε^2 < d := by
    have ht : Tendsto (fun ε : ℝ => B * ε^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun ε : ℝ => B*ε^2) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
    exact ht.eventually (gt_mem_nhds hd)
  filter_upwards [eventually_ge_atTop B] with C hBC
  filter_upwards [hb,Ioo_mem_nhdsGT hd,hsmall] with ε ht hε hε'
  intro f h h₀ t h₁ h₂ he
  have hp : 0 < t := by linarith
  have hc := lifted_smooth h hp
  obtain ⟨x,_,hz,hi,hh,hl⟩ := hu f h h₀ t h₁ h₂ he
  have hv := fun y hy z hz' => lifted_slopes h h₀ hK hp (hh y hy) (hh z hz')
  have hn := mul_nonneg hL.le hε.1.le
  refine ⟨transfer h hp (u := t-ε) (v := t+B*ε^2) (by linarith [hε.2]) le_rfl
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hBC (sq_nonneg ε))) hn
      (ht _ hc x hz hi hv t hl),?_⟩
  have hz' : fderiv ℝ (fun z => -lifted t f z) x = 0 := by rw [fderiv_fun_neg,hz,neg_zero]
  have hneg := ht _ hc.neg x hz' hi (by
      intro y hy z hz''
      rw [fderiv_fun_neg,fderiv_fun_neg,neg_sub_neg,norm_sub_rev]
      exact hv y hy z hz'') (-t) (by
        intro r hr hr'
        obtain ⟨y,hy,hy'⟩ := hl r hr hr'
        exact ⟨y,hy,congrArg Neg.neg hy'⟩)
  refine transfer h hp (u := t-B*ε^2) (v := t+ε) (by linarith)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hBC (sq_nonneg ε)) t) le_rfl hn ?_
  apply hneg.trans
  apply measure_mono
  rintro z ⟨hz₁,hz₂⟩
  change -lifted t f z ∈ Ioo (-t-ε) (-t+B*ε^2) at hz₂
  exact ⟨hz₁,show lifted t f z ∈ Ioo (t-B*ε^2) (t+ε) from
    ⟨by linarith [hz₂.2],by linarith [hz₂.1]⟩⟩

/-- Theorem B, both orientations. For each positive demand L, all sufficiently
large C work. The threshold for ε can depend on C. -/
theorem unequal_bands (hs : s ∈ choices μ) (hL : 0 < L) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      L*ε ≤ μ.real (Ioo (s-ε) (s+C*ε^2)) ∧
      L*ε ≤ μ.real (Ioo (s-C*ε^2) (s+ε)) := by
  obtain ⟨f,h,rfl,he⟩ := hs
  have hi : s ∈ Ioo (0:ℝ) 800 := he ▸ pass_inside h
  have hd : 0 < min (s/2) (800-s) :=
    lt_min (half_pos hi.1) (sub_pos.mpr hi.2)
  have hf : ContDiff ℝ ∞ (fderiv ℝ f) := h.smooth.fderiv_right (by simp)
  obtain ⟨K,hK⟩ := frame_compact.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  have hb : bounded f (max K 1) :=
    fun p hp => (hK p (inner_sub hp)).trans (le_max_left _ _)
  filter_upwards [uniform_bands hd (by positivity : 0 < max K 1) hL] with C hC
  filter_upwards [hC] with ε hε
  exact hε f h hb s (by linarith [min_le_left (s/2) (800-s)])
    (by linarith [min_le_right (s/2) (800-s)]) he

theorem quiet {K C : ℝ} (hK : ∀ᶠ t : ℝ in 𝓝[>] 0, μ.real (Ioo (s-t) s) ≤ K*t)
    (hhi : Tendsto (fun t => μ.real (Ico s (s+t)) / Real.sqrt t) (𝓝[>] 0) (𝓝 0))
    (hC : 0 < C) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, μ.real (Ioo (s-ε) (s+C*ε^2)) < (|K|+2)*ε := by
  have ht : Tendsto (fun ε : ℝ => C * ε^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Continuous (fun ε : ℝ => C*ε^2) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact mul_pos hC (sq_pos_of_pos (show 0 < ε from he))
  have hsmall := (hhi.comp ht).eventually (gt_mem_nhds
    (show 0 < 1/Real.sqrt C by positivity))
  filter_upwards [self_mem_nhdsWithin,hK,hsmall] with ε hε h₀ h₁
  have he : 0 < ε := hε
  change μ.real (Ico s (s+C*ε^2)) / √(C*ε^2) < 1/√C at h₁
  rw [div_lt_iff₀ (by positivity),Real.sqrt_mul hC.le,Real.sqrt_sq he.le,
    ← mul_assoc, one_div,inv_mul_cancel₀ (by positivity),one_mul] at h₁
  rw [← Ioo_union_Ico_eq_Ioo (sub_lt_self s he)
    (le_add_of_nonneg_right (by positivity : 0 ≤ C*ε^2))]
  apply lt_of_le_of_lt (measureReal_union_le _ _)
  linarith [mul_le_mul_of_nonneg_right (le_abs_self K) he.le]

/-- Equation (2) excludes a level for every terrain with this law. The left
band is open and the right band includes the central level, even for a law
that is not known to have a density. -/
theorem excluded
    (hlo : ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, μ.real (Ioo (s-t) s) ≤ K*t)
    (hhi : Tendsto (fun t => μ.real (Ico s (s+t)) / Real.sqrt t) (𝓝[>] 0) (𝓝 0)) :
    s ∉ choices μ := by
  intro hs
  obtain ⟨K,hK⟩ := hlo
  obtain ⟨C,hC,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (unequal_bands hs (L := |K| + 2) (by positivity))).exists
  obtain ⟨ε,h₁,h₂⟩ := (hb.and (quiet hK hhi hC)).exists
  exact h₂.not_ge h₁.1

end Missing
