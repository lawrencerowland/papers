import Paired.Lift
/-! The obstruction uses the supremum, even if there is no best walk.
Equality of laws forces every eligible pass to be a critical value
of any one reference terrain. -/
noncomputable section
open MeasureTheory Set Filter Metric Topology TwoSummits
open scoped ENNReal
namespace Paired
open Sard MountainPasses

def nearPeak := shrinkSq (-1,-1)
def farPeak := shrinkSq (1,1)

theorem near_in : nearPeak ∈ inside := shrink_in (by norm_num [frame,Prod.le_def])
theorem far_in : farPeak ∈ inside := shrink_in (by norm_num [frame,Prod.le_def])

def clockSquare (t : unitInterval) := 2*t.val-1
def clockDisc (t : ℝ) : unitInterval := projIcc 0 1 zero_le_one ((t+1)/2)

theorem clock_mem (t : unitInterval) : clockSquare t ∈ times :=
  ⟨by unfold clockSquare;linarith [t.property.1],by unfold clockSquare;linarith [t.property.2]⟩
@[simp] theorem start_disc : clockDisc (-1) = 0 := by
  ext
  norm_num [clockDisc,projIcc]
@[simp] theorem end_disc : clockDisc 1 = 1 := by
  ext
  norm_num [clockDisc,projIcc]

theorem to_disc {X Y : ℝ → ℝ} (hw : Walk X Y) :
    ∃ γ : Path nearPeak farPeak, range γ ⊆ disc ∧
      ∀ t, γ t = shrinkSq (X (clockSquare t), Y (clockSquare t)) := by
  have hc : Continuous clockSquare := by unfold clockSquare;fun_prop
  let γ := fun t => shrinkSq (X (clockSquare t),Y (clockSquare t))
  have hγ : Continuous γ := shrink_continuous.comp ((hw.1.comp_continuous hc clock_mem).prodMk
    (hw.2.1.comp_continuous hc clock_mem))
  have hs : γ 0 = nearPeak := by
    simp [γ,nearPeak,clockSquare,hw.2.2.1,hw.2.2.2.1]
  have he : γ 1 = farPeak := by
    norm_num [γ,farPeak,clockSquare,hw.2.2.2.2.1,hw.2.2.2.2.2.1]
  refine ⟨⟨⟨γ,hγ⟩,hs,he⟩,?_,fun _ => rfl⟩
  rintro _ ⟨t,rfl⟩
  exact inside_subset (shrink_in (walk_in hw (clock_mem t)))

variable {f g : Plane → ℝ} {s r : ℝ}

theorem from_disc (h : Admissible f) (hr : 0 < r) (γ : Path nearPeak farPeak)
    (hγ : ∀ t, r ≤ lifted s f (γ t)) : r ∈ floors f := by
  have hc : Continuous clockDisc := continuous_projIcc.comp (show Continuous
      (fun t : ℝ => (t+1)/2) by fun_prop)
  let F := fun t => growSq (γ (clockDisc t))
  have hF : Continuous F := grow_smooth.continuous.comp (γ.continuous.comp hc)
  have hi (t : ℝ) := lifted_above h (hr.trans_le (hγ (clockDisc t)))
  refine ⟨fun t => (F t).1,fun t => (F t).2,
    ⟨hF.fst.continuousOn,hF.snd.continuousOn,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [F,nearPeak]
  · simp [F,nearPeak]
  · simp [F,farPeak]
  · simp [F,farPeak]
  · intro t _
    exact (show F t ∈ strip ×ˢ strip from square_eq.symm ▸ (hi t).1)
  intro t _
  exact (hγ (clockDisc t)).trans (hi t).2

theorem lifted_pass (h : Admissible f) (he : bestPass f = s) :
    InteriorPass (lifted s f) nearPeak farPeak s := by
  have hi : s ∈ Ioo (0:ℝ) 800 := he ▸ pass_inside h
  have hc := (lifted_smooth h hi.1).continuous
  have h₁ : lifted s f nearPeak = 800 := by
    rw [lifted,nearPeak,restore,trim_high hi.1 (by norm_num [frame,Prod.le_def])
      (by rw [h.left];linarith [hi.2]),h.left]
  have h₂ : lifted s f farPeak = 800 := by
    rw [lifted,farPeak,restore,trim_high hi.1 (by norm_num [frame,Prod.le_def])
      (by rw [h.right];linarith [hi.2]),h.right]
  refine ⟨near_in,far_in,?_,le_antisymm ?_ ?_,h₁.symm ▸ hi.2,h₂.symm ▸ hi.2,?_⟩
  · intro hq
    have hh := congrArg growSq hq
    norm_num [nearPeak,farPeak] at hh
  · by_contra! hs
    obtain ⟨r,⟨X,Y,hw,hr⟩,hlt⟩ := exists_lt_of_lt_csSup (floors_nonempty h)
      (show max (passHeight (lifted s f) nearPeak farPeak) (s/2) < bestPass f by
        rw [he]; exact max_lt hs (by linarith [hi.1]))
    obtain ⟨γ,hγ,hg⟩ := to_disc hw
    obtain ⟨m,hm⟩ := ((isCompact_range γ.continuous).image hc).exists_isLeast
      ((range_nonempty γ).image _)
    have hm' : m ≤ passHeight (lifted s f) nearPeak farPeak :=
      le_csSup (minima_bdd _ _ _) ⟨γ,hγ,hm⟩
    obtain ⟨_,⟨t,rfl⟩,rfl⟩ := hm.1
    rw [hg,lifted,restore,trim_high hi.1 (walk_in hw (clock_mem t))
      ((max_lt_iff.mp hlt).2.le.trans (hr _ (clock_mem t)))] at hm'
    exact (max_lt_iff.mp hlt).1.not_ge ((hr _ (clock_mem t)).trans hm')
  · apply csSup_le (minima_nonempty hc.continuousOn (inside_subset near_in) (inside_subset far_in))
    rintro r ⟨γ,_,hr⟩
    by_contra! hl
    have hm := from_disc h (hi.1.trans hl) γ
      (s := s) (fun t => hr.2 (mem_image_of_mem _ (mem_range_self t)))
    exact hl.not_ge ((le_csSup (floors_bdd _) hm).trans_eq he)
  rintro ⟨z,hz,hz'⟩
  exact hi.1.ne' (hz'.symm.trans (lifted_rim s f hz))

theorem lift_band (h : Admissible f) (hs : 0 < s) {ε : ℝ} (he : ε < s/2) :
    volume (band (lifted s f) s ε) ≤ ENNReal.ofReal (1/16) * volume (slab f frame s ε) := by
  rw [← grow_area (show MeasurableSet (slab f frame s ε) from
    measurableSet_Icc.inter (h.smooth.continuous.measurable measurableSet_ball))]
  apply measure_mono
  intro z hz
  have h1 : s/2 ≤ lifted s f z := by
    have hq := mem_ball.mp hz.2
    rw [Real.dist_eq,abs_lt] at hq
    linarith
  obtain ⟨hx,hu⟩ := lifted_above h ((half_pos hs).trans_le h1)
  refine ⟨hx,?_⟩
  have he' : lifted s f z = f (growSq z) := trim_high hs hx (h1.trans hu)
  change f (growSq z) ∈ ball s ε
  exact he' ▸ (show lifted s f z ∈ ball s ε from hz.2)

theorem band_law (h : Admissible f) (s ε : ℝ) :
    volume (slab f frame s ε) = Measure.map f ground (ball s ε) := by
  rw [Measure.map_apply h.smooth.continuous.measurable measurableSet_ball,ground,square_eq,
    Measure.restrict_apply' (show MeasurableSet frame from measurableSet_Icc),inter_comm]
  rfl

theorem pass_unbounded (h : Admissible f) (he : bestPass f = s) :
    ¬ BoundedBand f s frame := by
  rintro ⟨C,hC,hb⟩
  have hs : 0 < s := he ▸ (pass_inside h).1
  have hm : Modulus id :=
    ⟨continuousOn_id,fun _ _ _ _ hh => hh,concaveOn_id (convex_Icc _ _),rfl,rfl⟩
  have hc := lifted_smooth h hs
  have ht := infinite_density (smooth_regular hc) hm osgood_id (lifted_pass h he)
  obtain ⟨ε,⟨hε,hb'⟩,hl⟩ := (((eventually_mem_set.mpr (Ioo_mem_nhdsGT (half_pos hs))).and hb).and
    (ht.eventually (eventually_gt_atTop (1/Real.pi * (1/16*C))))).exists
  have hu := (lift_band h hs hε.2).trans (mul_le_mul_of_nonneg_left hb' (zero_le _))
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/16)] at hu
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  have hε' := hε.1
  rw [ENNReal.toReal_ofReal (by positivity)] at hi
  rw [density_area hc.continuous.continuousOn] at hl
  apply hl.not_ge
  rw [div_le_iff₀ (by positivity : 0 < 2*ε)]
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1/Real.pi)).trans (by
    nlinarith [show 0 ≤ 1/Real.pi*(1/16*C)*ε by positivity])

theorem reference_critical (hg : Admissible g) (hs : s ∈ choices (Measure.map g ground)) :
    ∃ p ∈ Sard.inner, g p = s ∧ fderiv ℝ g p = 0 := by
  obtain ⟨u,hu,hL,hb⟩ := hs
  have hp : 0 < s := hb ▸ (pass_inside hu).1
  by_contra! hn
  have hr (p : Plane) (h : p ∈ frame) (he : g p = s) : fderiv ℝ g p ≠ 0 := by
    have hi : p ∈ Sard.inner := by_contra fun hq => hp.ne' (he.symm.trans (hg.rim p h hq))
    exact hn _ hi he
  obtain ⟨C,hC,h⟩ := regular_area hg.smooth hr
  apply pass_unbounded hu hb
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with ε he
  rwa [band_law hu,hL,← band_law hg]

theorem choices_box (μ : Measure ℝ) : BoxZero (choices μ) := by
  rcases (choices μ).eq_empty_or_nonempty with he|⟨s,hs⟩
  · rw [he]
    exact fun k => ⟨1,fun r _ hr => ⟨∅,by
      simpa using (mul_le_of_le_one_left (by positivity : 0 ≤ r)
        (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 0) (by norm_num) (n := k))).trans hr,by simp⟩⟩
  obtain ⟨g,hg,rfl,_⟩ := hs
  apply box_mono _ (critical_values hg.smooth)
  intro t ht
  obtain ⟨p,hp,he,hd⟩ := reference_critical hg ht
  exact ⟨p,⟨inner_sub hp,hd⟩,he⟩

end Paired
