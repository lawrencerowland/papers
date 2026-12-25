import MountainPasses.Ridge.Area.Mixing
import MountainPasses.Law
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff ENNReal Real Gradient
namespace MountainPasses.Ridge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {w v k : E → ℂ → ℝ}

/-- A family of changes of coordinates on the plane. Smoothness is
joint, including that of the inverse. We require exact transfer of
all nonnegative Borel tests, without imposing a bound on the test. -/
structure Motion (U : Set E) (w v : E → ℂ → ℝ) where
  T : E → ℂ → ℂ
  S : E → ℂ → ℂ
  smooth : SmoothAtAll U T
  back : SmoothAtAll U S
  left : ∀ p ∈ U, ∀ z, S p (T p z) = z
  right : ∀ p ∈ U, ∀ z, T p (S p z) = z
  preserves : ∀ p ∈ U, ∀ z, T p z ∈ disc ↔ z ∈ disc
  moves : ∀ p ∈ U, Transfers (w p) (v p) (T p)

def Motion.homeo (f : Motion U w v) {p : E} (hp : p ∈ U) : ℂ ≃ₜ ℂ where
  toFun := f.T p
  invFun := f.S p
  left_inv := f.left _ hp
  right_inv := f.right _ hp
  continuous_toFun := (f.smooth.slice hp).continuous
  continuous_invFun := (f.back.slice hp).continuous

def Motion.symm (f : Motion U w v) : Motion U v w where
  T := f.S
  S := f.T
  smooth := f.back
  back := f.smooth
  left := f.right
  right := f.left
  preserves p hp z := by simpa only [f.right p hp] using (f.preserves p hp (f.S p z)).symm
  moves p hp h hh := by
    have ht := f.moves p hp (h ∘ f.S p) (hh.comp (f.back.slice hp).continuous.measurable)
    simp only [Function.comp_apply, f.left p hp] at ht
    exact ht.symm

def Motion.trans (f : Motion U w v) (g : Motion U v k) : Motion U w k where
  T p z := g.T p (f.T p z)
  S p z := f.S p (g.S p z)
  smooth p hp z := (g.smooth p hp (f.T p z)).comp (g := Function.uncurry g.T)
    (p,z) (contDiffAt_fst.prodMk (f.smooth p hp z))
  back p hp z := (f.back p hp (g.S p z)).comp (g := Function.uncurry f.S)
    (p,z) (contDiffAt_fst.prodMk (g.back p hp z))
  left p hp z := by rw [g.left p hp, f.left p hp]
  right p hp z := by rw [f.right p hp, g.right p hp]
  preserves p hp z := (g.preserves p hp _).trans (f.preserves p hp _)
  moves p hp h hh :=
    (f.moves p hp (h ∘ g.T p) (hh.comp (g.smooth.slice hp).continuous.measurable)).trans
      (g.moves p hp h hh)

omit [FiniteDimensional ℝ E] in
theorem Motion.restricted (f : Motion U w v) {p : E} (hp : p ∈ U)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in disc, ENNReal.ofReal (w p z) * g (f.T p z)) =
      ∫⁻ z in disc, ENNReal.ofReal (v p z) * g z := by
  rw [← lintegral_indicator disc_closed.measurableSet,← lintegral_indicator disc_closed.measurableSet]
  refine Eq.trans (lintegral_congr ?_) ((f.moves p hp (disc.indicator g)
    (hg.indicator disc_closed.measurableSet)).trans (lintegral_congr ?_))
  · intro z
    by_cases hz : z ∈ disc
    · rw [indicator_of_mem hz, indicator_of_mem ((f.preserves p hp z).mpr hz)]
    rw [indicator_of_notMem hz, indicator_of_notMem (mt (f.preserves p hp z).mp hz), mul_zero]
  · intro z
    simp only [indicator, mul_ite,mul_zero]

abbrev xy := Complex.equivRealProdCLM
def rect (w : E → ℂ → ℝ) (p : E) (z : XY) := w p (xy.symm z)
def inPlane (T : E → XY → XY) (p : E) (z : ℂ) := xy.symm (T p (xy z))

omit [FiniteDimensional ℝ E] in
theorem rect_smooth (h : SmoothAtAll U w) : SmoothAtAll U (rect w) := by
  intro p hp z
  exact (h p hp (xy.symm z)).comp (g := Function.uncurry w) (p,z)
    (contDiffAt_fst.prodMk (xy.symm.contDiff.contDiffAt.comp (p,z) contDiffAt_snd))

omit [FiniteDimensional ℝ E] in
theorem plane_smooth {T : E → XY → XY} (h : SmoothAtAll U T) : SmoothAtAll U (inPlane T) := by
  intro p hp z
  have hs := (h p hp (xy z)).comp (p,z)
    (contDiffAt_fst.prodMk (xy.contDiff.contDiffAt.comp (p,z) contDiffAt_snd))
  exact xy.symm.contDiff.contDiffAt.comp (p,z) hs

theorem big_exterior {z : ℂ} (hz : 1/2 + 1/16 ≤ ‖z‖^2) : exterior (xy z) := by
  change 1/2 ≤ |z.re| ∨ 1/2 ≤ |z.im|
  by_contra! hn
  rw [Complex.sq_norm,Complex.normSq_apply] at hz
  nlinarith [sq_abs z.re,sq_abs z.im,abs_nonneg z.re,abs_nonneg z.im,hn.1,hn.2]

theorem outside_exterior {z : ℂ} (hz : z ∉ disc) : exterior (xy z) := by
  simp only [disc,mem_closedBall,dist_zero_right,not_le] at hz
  exact big_exterior (by nlinarith)

omit [FiniteDimensional ℝ E] in
theorem inPlane_inv (f : BoxMap U (rect w) (rect v)) {p : E} (hp : p ∈ U) (z : ℂ) :
    inPlane f.S p (inPlane f.T p z) = z := by
  simp only [inPlane,ContinuousLinearEquiv.apply_symm_apply,f.left p hp,
    ContinuousLinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] in
theorem inPlane_off (f : BoxMap U (rect w) (rect v)) {p : E} (hp : p ∈ U)
    {z : ℂ} (hz : exterior (xy z)) : inPlane f.T p z = z := by
  rw [inPlane,f.off p hp _ hz,ContinuousLinearEquiv.symm_apply_apply]

def fromBox (f : BoxMap U (rect w) (rect v)) : Motion U w v where
  T := inPlane f.T
  S := inPlane f.S
  smooth := plane_smooth f.smooth
  back := plane_smooth f.back
  left _ hp := inPlane_inv f hp
  right _ hp := inPlane_inv f.symm hp
  preserves p hp z := by
    by_cases hz : z ∈ disc
    · exact iff_of_true (by
        by_contra hn
        have he := inPlane_off f.symm hp (outside_exterior hn)
        change inPlane f.S p (inPlane f.T p z) = _ at he
        rw [inPlane_inv f hp] at he
        exact hn (he ▸ hz)) hz
    rw [inPlane_off f hp (outside_exterior hz)]
  moves p hp g hg := by
    have eq (F : ℂ → ℝ≥0∞) : (∫⁻ z, F z) = ∫⁻ u : XY, F (xy.symm u) :=
      (Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding F).symm
    rw [eq,eq (fun z => ENNReal.ofReal (v p z)*g z)]
    simp only [inPlane,ContinuousLinearEquiv.apply_symm_apply]
    exact f.moves p hp (g ∘ xy.symm) (hg.comp xy.symm.continuous.measurable)

end MountainPasses.Ridge
