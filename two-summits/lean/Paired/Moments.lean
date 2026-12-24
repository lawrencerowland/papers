import Paired.Law
import Paired.Walking
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The two endpoints share a height law. Straight interpolation keeps
the mean but strictly decreases the second moment between the endpoints. -/
noncomputable section
open MeasureTheory Set Filter Topology TwoSummits
namespace Paired

def mix (t : ℝ) (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := (1-t)*f p + t*g p
def surface (deep : Bool) := Function.uncurry (height deep)
def blend (t : ℝ) := mix t (surface false) (surface true)
def energy (f : ℝ × ℝ → ℝ) := ∫ p, (f p)^2 ∂ground
def gap (f g : ℝ × ℝ → ℝ) := ∫ p, (f p - g p)^2 ∂ground

variable {f g : ℝ × ℝ → ℝ}

theorem integrable (hf : Continuous f) : Integrable f ground :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem gap_pos (hf : Continuous f) (hg : Continuous g) (h : f (0,0) ≠ g (0,0)) :
    0 < gap f g := by
  have hc : Continuous (fun p => (f p-g p)^2) := (hf.sub hg).pow 2
  unfold gap
  rw [integral_pos_iff_support_of_nonneg (fun p => sq_nonneg _) (integrable hc),
    ground,Measure.restrict_apply' (show MeasurableSet (strip ×ˢ strip) from
      measurableSet_Icc.prod measurableSet_Icc)]
  apply Measure.measure_pos_of_mem_nhds volume (x := ((0:ℝ),(0:ℝ)))
  have hm : strip ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  exact inter_mem (hc.continuousAt.eventually_ne
    (pow_ne_zero 2 (sub_ne_zero.mpr h))) (prod_mem_nhds hm hm)

theorem equal_moment (hf : Continuous f) (hg : Continuous g)
    (he : Measure.map f ground = Measure.map g ground) (k : ℝ → ℝ) (hk : Continuous k) :
    (∫ p, k (f p) ∂ground) = ∫ p, k (g p) ∂ground := by
  rw [← integral_map hf.measurable.aemeasurable hk.aestronglyMeasurable,
    ← integral_map hg.measurable.aemeasurable hk.aestronglyMeasurable,he]

theorem energy_mix (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    energy (mix t f g) =
      (1-t)*energy f + t*energy g - (t*(1-t))*gap f g := by
  have ha := (integrable (hf.pow 2)).const_mul (1-t)
  have hb := (integrable (hg.pow 2)).const_mul t
  have hc := (integrable ((hf.sub hg).pow 2)).const_mul (t*(1-t))
  have hab : Integrable (fun p => (1-t)*(f p)^2 + t*(g p)^2) ground := ha.add hb
  unfold energy gap
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add ha hb,
    ← integral_sub hab hc]
  apply integral_congr_ae
  filter_upwards with p
  simp only [mix]
  ring

theorem surf_cont (deep : Bool) : Continuous (surface deep) := (smooth deep).continuous

theorem distinct_at_pass : surface false (0,0) ≠ surface true (0,0) := by
  have ha (d : Bool) : surface d (0,0) = saddle d := by
    simpa [surface] using on_spine d (show (0:ℝ) ∈ strip by norm_num [strip])
  rw [ha,ha]
  norm_num [saddle]

theorem same_mean (t : ℝ) :
    (∫ p, blend t p ∂ground) = ∫ p, surface false p ∂ground := by
  have he : (∫ p, surface false p ∂ground) = ∫ p, surface true p ∂ground :=
    equal_moment (surf_cont false) (surf_cont true) height_law id continuous_id
  unfold blend mix
  rw [integral_add ((integrable (surf_cont false)).const_mul _)
    ((integrable (surf_cont true)).const_mul _), integral_const_mul,integral_const_mul,he]
  ring

theorem energy_deficit (t : ℝ) :
    energy (blend t) = energy (surface false) - t*(1-t)*gap (surface false) (surface true) := by
  have he : energy (surface false) = energy (surface true) :=
    equal_moment (surf_cont false) (surf_cont true) height_law (fun z => z^2) (by fun_prop)
  rw [blend,energy_mix (surf_cont false) (surf_cont true),he]
  ring

theorem less_energy {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    energy (blend t) < energy (surface false) := by
  rw [energy_deficit]
  exact sub_lt_self _ (mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2))
    (gap_pos (surf_cont false) (surf_cont true) distinct_at_pass))

theorem changed_law {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Measure.map (blend t) ground ≠ Measure.map (surface false) ground := by
  intro he
  have hc : Continuous (blend t) :=
    (continuous_const.mul (surf_cont false)).add (continuous_const.mul (surf_cont true))
  exact (less_energy ht).ne (equal_moment hc (surf_cont false) he (fun z => z^2) (by fun_prop))

end Paired
