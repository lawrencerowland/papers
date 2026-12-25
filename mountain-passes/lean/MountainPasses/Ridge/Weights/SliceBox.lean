import MountainPasses.Ridge.Weights.WindowWeight

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

theorem trim {X : Type} [MeasurableSpace X] {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    {f : X → ℝ≥0∞} (h : ∀ x ∉ s, f x = 0) :
    (∫⁻ x in s, f x ∂μ) = ∫⁻ x, f x ∂μ := by
  rw [← lintegral_indicator hs,indicator_eq_self.mpr]
  exact fun x hx => by_contra fun hn => hx (h x hn)

namespace Window
variable {H : XY → ℝ} {p : XY} {x y a b : ℝ} {A : Set XY}

namespace Box
variable (B : Box H A p) {q : XY}

theorem line (h1 : ∀ z, H z ≤ 1) (x : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ y, ENNReal.ofReal (B.wt (x,y)) * g (H (x,y))) =
      ENNReal.ofReal (B.cross x) * ∫⁻ t in Iic (1:ℝ), ENNReal.ofReal (B.height t)*g t := by
  by_cases hx : x ∈ closedBall p.1 B.cross.rOut
  · have hu := B.use x hx
    let v := fun t => ENNReal.ofReal (B.height t)*g t
    have hn (t) (ht : t ∉ walk H x '' Icc B.a B.b) : v t = 0 := by
      have he := not_not.mp (mt (B.inside hx (y := t)) ht)
      simp [v,he]
    have hi : MeasurableSet (walk H x '' Icc B.a B.b) :=
      (isCompact_Icc.image_of_continuousOn hu.cont).measurableSet
    have he : (∫⁻ t in Iic (1:ℝ), v t) = ∫⁻ t in walk H x '' Icc B.a B.b, v t := by
      rw [trim hi hn,trim measurableSet_Iic]
      intro t ht
      apply hn
      rintro ⟨y,_,rfl⟩
      exact ht (h1 _)
    have hj := lintegral_image_eq_lintegral_abs_deriv_mul
      (f := walk H x) (f' := fun y => speed H (x,y)) measurableSet_Icc
      (fun _ ht => (walk_d (hu.1 _ ht).2).hasDerivWithinAt)
      (hu.strict.elim StrictMonoOn.injOn StrictAntiOn.injOn) v
    change _ = _ * ∫⁻ t in Iic (1:ℝ), v t
    rw [he,hj,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have ho : ∀ y ∉ Icc B.a B.b, ENNReal.ofReal (B.wt (x,y)) * g (H (x,y)) = 0 := by
      intro y hy
      simp [wt,hy]
    rw [← trim measurableSet_Icc ho]
    apply setLIntegral_congr_fun measurableSet_Icc
    intro y hy
    simp only [wt,if_pos hy,ENNReal.ofReal_mul B.cross.nonneg,ENNReal.ofReal_mul (abs_nonneg _),
      v,walk,mul_assoc]
  have he := B.cross.zero_of_le_dist (le_of_not_ge hx)
  simp [wt,he]

def mass (B : Box H A p) (s : Set ℝ) := ∫ x in s, B.cross x

theorem mass_nn (s : Set ℝ) : 0 ≤ B.mass s :=
  integral_nonneg fun _ => B.cross.nonneg

theorem mass_pos : 0 < B.mass univ := by
  rw [mass,Measure.restrict_univ]
  apply B.cross.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    B.cross.hasCompactSupport (fun x => B.cross.nonneg) (x := p.1)
  rw [B.cross.one_of_mem_closedBall (mem_closedBall_self B.cross.rIn_pos.le)]
  exact one_ne_zero

theorem rectangle (hc : Continuous H) (h1 : ∀ z, H z ≤ 1) (s : Set ℝ)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in s ×ˢ (univ : Set ℝ), ENNReal.ofReal (B.wt z) * g (H z)) =
      ∫⁻ t in Iic (1:ℝ), ENNReal.ofReal (B.mass s * B.height t)*g t := by
  have hm : Measurable (fun z => ENNReal.ofReal (B.wt z) * g (H z)) :=
    (B.smooth hc).continuous.measurable.ennreal_ofReal.mul (hg.comp hc.measurable)
  rw [Measure.volume_eq_prod,setLIntegral_prod _ hm.aemeasurable]
  simp only [Measure.restrict_univ,B.line h1, ENNReal.ofReal_mul (B.mass_nn s),mul_assoc]
  rw [lintegral_mul_const _ B.cross.continuous.measurable.ennreal_ofReal,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mass,ofReal_integral_eq_lintegral_ofReal B.cross.integrable.integrableOn
      (Eventually.of_forall fun _ => B.cross.nonneg)]

end Box
end Window
end MountainPasses.Ridge
