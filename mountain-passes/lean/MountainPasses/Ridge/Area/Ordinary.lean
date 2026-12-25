import MountainPasses.Ridge.Area.PolarTransfer

/-! A fixed diameter and a moving collar. First rearrange columns, then rows,
then columns again. Finally change squared radius. No flow theorem is used. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {w : E → ℂ → ℝ} {a c : E → ℝ} {p : E}

def ordinary (_p : E) (_z : ℂ) : ℝ := 1
def shells (c : E → ℝ) (p : E) := Shell.density (c p)

omit [FiniteDimensional ℝ E] in
theorem lift_shell {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : ℝ → ℂ → Y} (hc : ∀ p ∈ U, ContDiffAt ℝ ∞ c p)
    (hg : ∀ p ∈ U, ∀ z, ContDiffAt ℝ ∞ (Function.uncurry g) (c p,z)) :
    SmoothAtAll U (fun p => g (c p)) :=
  fun p hp z => (hg p hp z).comp (g := Function.uncurry g)
    (p,z) (((hc p hp).comp (p,z) contDiffAt_fst).prodMk contDiffAt_snd)

namespace Background
variable (b : Background U a c) (hc : ∀ p ∈ U, c p < 1)

def radial (b : Background U a c) (hc : ∀ p ∈ U, c p < 1) :
    Motion U (shells c) ordinary where
  T p := Shell.expand (c p)
  S p := Shell.shrink (c p)
  smooth := lift_shell b.sm (fun p hp => Shell.expand_sm ⟨b.pos p hp,hc p hp⟩)
  back := lift_shell b.sm (fun p hp => Shell.shrink_sm ⟨b.pos p hp,hc p hp⟩)
  left p hp := Shell.shrink_expand ⟨b.pos p hp,hc p hp⟩
  right p hp := Shell.expand_shrink ⟨b.pos p hp,hc p hp⟩
  preserves p hp := Shell.expand_disc ⟨b.pos p hp,hc p hp⟩
  moves p hp := Shell.transfer ⟨b.pos p hp,hc p hp⟩

include b hc
omit [FiniteDimensional ℝ E] in
theorem admissible : BoxWeight U a c (rect (shells c)) where
  toBackground := b
  smooth := rect_smooth (lift_shell b.sm fun _ _ _ => Shell.density_sm.contDiffAt)
  even p _ x y := by
    unfold col rect shells Shell.density
    simp only [Complex.sq_norm,Complex.normSq_apply]
    change Shell.weight (c p) (x*x+(-y)*(-y)) = Shell.weight (c p) (x*x+y*y)
    rw [neg_mul_neg]
  edge p _ z hz := by
    apply Shell.weight_hi
    rw [Complex.sq_norm,Complex.normSq_apply]
    change 1/4 ≤ z.1*z.1+z.2*z.2
    rcases hz with h|h
    · nlinarith [sq_abs z.1,sq_nonneg z.2]
    nlinarith [sq_abs z.2,sq_nonneg z.1]
  lower p hp z :=
    lt_of_lt_of_le (mul_lt_of_lt_one_left (b.pos p hp) (by linarith [(b.small p hp).2]))
      (Shell.weight_le ⟨b.pos p hp,hc p hp⟩ _)

omit [FiniteDimensional ℝ E] in
theorem total (hp : p ∈ U) : (∫ z in disc, shells c p z) = π := by
  have hh := (b.radial hc).restricted hp (fun _ => 1) measurable_const
  simp only [ordinary,mul_one,ENNReal.ofReal_one, setLIntegral_one,volume_disc] at hh
  have hcc : Continuous (shells c p) :=
    Shell.density_sm.continuous.comp (continuous_const.prodMk continuous_id)
  rw [integral_eq_lintegral_of_nonneg_ae (f := shells c p)
    (Eventually.of_forall fun z => (Shell.weight_pos ⟨b.pos p hp,hc p hp⟩ (‖z‖^2)).le)
    hcc.aestronglyMeasurable,hh,ENNReal.toReal_ofReal Real.pi_pos.le]

end Background

structure Normalized (U : Set E) (a c : E → ℝ) (w : E → ℂ → ℝ) : Prop
    extends BoxWeight U a c (rect w) where
  small_c : ∀ p ∈ U, c p < 1
  total : ∀ p ∈ U, (∫ z in disc, w p z) = π

namespace Normalized

variable (h : Normalized U a c w)

def first (h : Normalized U a c w) : BoxMap U (rect w) (rect (shells c)) :=
  h.toBoxWeight.connect (h.toBackground.admissible h.small_c) fun p hp =>
    equal_mass h.toBoxWeight (h.toBackground.admissible h.small_c) hp
      ((h.total p hp).trans (h.toBackground.total h.small_c hp).symm)

def flatten (h : Normalized U a c w) : Motion U w ordinary :=
  (fromBox h.first).trans (h.toBackground.radial h.small_c)

include h

theorem fixed (hp : p ∈ U) {x : ℝ} (hx : |x| ≤ 1/4) :
    h.flatten.T p x = x := by
  change Shell.expand (c p) (xy.symm (h.first.T p (x,0))) = _
  rw [h.first.axis p hp]
  apply Shell.expand_low
  change ‖(x:ℂ)‖^2 ≤ 1/16
  rw [Complex.norm_real,Real.norm_eq_abs]
  nlinarith [abs_nonneg x]

theorem outer (hp : p ∈ U) {z : ℂ} (hz : 9/16 ≤ ‖z‖^2) :
    1-‖h.flatten.T p z‖^2 = c p * (1-‖z‖^2) := by
  change 1-‖Shell.expand (c p) (inPlane h.first.T p z)‖^2 = _
  rw [inPlane_off h.first hp (big_exterior (by linarith : 1/2+1/16 ≤ ‖z‖^2)),
    Shell.norm_expand ⟨h.pos p hp,h.small_c p hp⟩,
    Shell.sigma_hi _ (show 1/4 ≤ ‖z‖^2 by linarith)]
  ring

theorem boundary (hp : p ∈ U) (F : ℂ → ℝ)
    (hF : ∀ z, 9/16 ≤ ‖z‖^2 → F z = c p*(1-‖z‖^2))
    {z : ℂ} (hz : 1-c p*(1-9/16) ≤ ‖z‖^2) :
    F (h.flatten.S p z) = 1-‖z‖^2 := by
  have hs : c p ∈ Ioo (0:ℝ) 1 := ⟨h.pos p hp,h.small_c p hp⟩
  let y := Shell.shrink (c p) z
  have hy : 9/16 ≤ ‖y‖^2 := by
    rw [← (Shell.sigma_strict hs).le_iff_le,Shell.sigma_hi _ (by norm_num),
      ← Shell.norm_expand hs,show Shell.expand (c p) y = z from Shell.expand_shrink hs z]
    exact hz
  have he : h.flatten.S p z = y :=
    inPlane_off h.first.symm hp (big_exterior (by linarith : 1/2+1/16 ≤ ‖y‖^2))
  have hh := h.outer hp (he.symm ▸ hy)
  rw [h.flatten.right p hp] at hh
  exact (hF _ (he.symm ▸ hy)).trans hh.symm

end Normalized
end MountainPasses.Ridge
