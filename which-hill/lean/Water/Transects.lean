import Water.Pack

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Water.Detour
open Paired Paired.Sard

variable {K J : Set Plane} {p q r : Plane} {s t d e a b c : ℝ} {f : Plane → ℝ}

variable {C L : ℝ}

def Axes (L : ℝ) (f : Plane → ℝ) :=
  (∀ x ∈ strip, Controlled L (fun y => f (x,y))) ∧
  (∀ y ∈ strip, Controlled L (fun x => f (x,y)))

theorem price_m (C a : ℝ) : Measurable (price C a) := by
  unfold price
  exact (measurable_const.div (measurable_const.sub measurable_id).sqrt).ennreal_ofReal

theorem prices (C : ℝ) : Measurable (Function.uncurry (price C)) := by
  exact (measurable_const.div (measurable_fst.sub measurable_snd).sqrt).ennreal_ofReal

theorem product : ground = (volume.restrict strip).prod (volume.restrict strip) := by
  rw [Measure.prod_restrict]
  rfl

theorem size : volume strip = 4 := by
  rw [strip,Real.volume_Icc]
  norm_num

theorem mass : ground univ = 16 := by
  rw [product, ← univ_prod_univ, Measure.prod_prod]
  norm_num [size]

instance finiteGround : IsFiniteMeasure ground := ⟨by rw [mass]; norm_num⟩

theorem first_visit : (∫⁻ _x in strip, (1 : ℝ≥0∞)) = 4 := by
  rw [setLIntegral_const, size, one_mul]

theorem transects (hf : Continuous f) (hc : 0 < C) (h : Axes (C^2) f)
    (T : Trip (dry f a) P Q d) (hm : LeastTime f a d) :
    ENNReal.ofReal d ≤ 8 + 2 * ∫⁻ z, price C a z ∂Measure.map f ground := by
  have hh := from_accounts T hm (bill hc h.1) (bill hc (f := other f) h.2)
  rw [lintegral_add_left (measurable_const (a := (1:ℝ≥0∞))),lintegral_add_left (measurable_const (a := (1:ℝ≥0∞))), first_visit] at hh
  simp only [other] at hh
  have hi := (price_m C a).comp hf.measurable
  rw [lintegral_map (price_m C a) hf.measurable, product]
  rw [← lintegral_prod (fun p => price C a (f p)) hi.aemeasurable,
      ← lintegral_prod_symm (fun p => price C a (f p)) hi.aemeasurable] at hh
  convert hh using 1
  ring
end Water.Detour
