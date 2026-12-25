import MountainPasses.Ridge.Area.Solving
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def cum (b : ℝ) (w : ℝ → ℝ) (x : ℝ) := ∫ t in -b..x, w t

def shift (b : ℝ) (w v : ℝ → ℝ) (x : ℝ) :=
  Function.invFun (cum b v) (cum b w x)

variable {b : ℝ} {w v : ℝ → ℝ}

theorem cum_hasDerivAt (hw : Continuous w) (b x : ℝ) : HasDerivAt (cum b w) (w x) x :=
  intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
    (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt

theorem cum_inj (hw : Continuous w) (hp : ∀ x, 0 < w x) (b : ℝ) :
    StrictMono (cum b w) :=
  strictMono_of_deriv_pos fun x => (cum_hasDerivAt hw b x).deriv.symm ▸ hp x

theorem smooth_interval {U : Set E} {f : E × ℝ → ℝ} (ho : IsOpen U)
    (hf : ∀ p ∈ U, ∀ t : ℝ, ContDiffAt ℝ ∞ f (p,t)) (a b : ℝ)
    {p : E} (hp : p ∈ U) : ContDiffAt ℝ ∞ (fun q => ∫ t in a..b, f (q,t)) p := by
  have go (u v : ℝ) (hu : u ≤ v) :
      ContDiffAt ℝ ∞ (fun q => ∫ t in u..v, f (q,t)) p := by
    simp only [intervalIntegral.integral_of_le hu, ← integral_Icc_eq_integral_Ioc]
    exact (param_smooth (f := f) (μ := volume) ho isCompact_Icc
      (fun q hq t _ => hf q hq t)).contDiffAt (ho.mem_nhds hp)
  rcases le_total a b with h|h
  · exact go a b h
  simp_rw [intervalIntegral.integral_symm b a]
  exact (go b a h).neg

theorem cum_smooth {U : Set E} {f : E × ℝ → ℝ} (ho : IsOpen U)
    (hf : ∀ p ∈ U, ∀ t : ℝ, ContDiffAt ℝ ∞ f (p,t)) (b : ℝ)
    {p : E} (hp : p ∈ U) (x : ℝ) :
    ContDiffAt ℝ ∞ (fun q : E × ℝ => cum b (fun t => f (q.1,t)) q.2) (p,x) := by
  let G : (E × ℝ) × ℝ → ℝ := fun z => f (z.1.1,(z.1.2+b)*z.2+ -b)
  have H := smooth_interval (f := G) (ho.preimage (continuous_fst (Y := ℝ)))
    (fun q hq t => (hf q.1 hq ((q.2+b)*t+ -b)).comp (q,t)
      (show ContDiffAt ℝ ∞ (fun z : (E × ℝ) × ℝ => (z.1.1,(z.1.2+b)*z.2+ -b)) (q,t) by
        fun_prop)) 0 1 (p := (p,x)) hp
  apply ((show ContDiffAt ℝ ∞ (fun q : E × ℝ => q.2+b) (p,x) by fun_prop).mul H).congr_of_eventuallyEq
  filter_upwards with q
  simpa [cum, G,smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_add (fun t => f (q.1,t)) (a := 0) (b := 1)
      (q.2+b) (-b)).symm

structure Matching (b : ℝ) (w v : ℝ → ℝ) : Prop where
  hw : Continuous w
  hv : Continuous v
  wp : ∀ t, 0 < w t
  vp : ∀ t, 0 < v t
  off : ∀ t, b ≤ |t| → w t = v t
  mass : cum b w b = cum b v b

namespace Matching

variable (h : Matching b w v)
include h

theorem symm : Matching b v w :=
  ⟨h.hv,h.hw,h.vp,h.wp,fun t ht => (h.off t ht).symm,h.mass.symm⟩

theorem outside (x : ℝ) (hx : b ≤ |x|) : cum b w x = cum b v x := by
  rcases le_abs.mp hx with ha|ha
  · unfold cum
    rw [← intervalIntegral.integral_add_adjacent_intervals (h.hw.intervalIntegrable _ b)
      (h.hw.intervalIntegrable b x), ← intervalIntegral.integral_add_adjacent_intervals
        (h.hv.intervalIntegrable _ b) (h.hv.intervalIntegrable b x)]
    refine congrArg₂ (· + ·) h.mass (intervalIntegral.integral_congr ?_)
    rw [uIcc_of_le ha]
    exact fun y hy => h.off y (hy.1.trans (le_abs_self _))
  · refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_ge (show x ≤ -b by linarith)]
    exact fun y hy => h.off y ((show b ≤ -y by linarith [hy.2]).trans (neg_le_abs _))

theorem range_sub : range (cum b w) ⊆ range (cum b v) := by
  rintro _ ⟨x,rfl⟩
  by_cases hx : b ≤ |x|
  · exact ⟨x,(h.outside x hx).symm⟩
  have hxs := abs_lt.mp (lt_of_not_ge hx)
  have h1 : cum b v (-b) = cum b w (-b) := by simp [cum]
  have h2 := cum_inj h.hw h.wp b
  have hc : Continuous (cum b v) := continuous_iff_continuousAt.mpr fun y =>
    (cum_hasDerivAt h.hv _ y).continuousAt
  obtain ⟨y,_,hy⟩ := intermediate_value_Icc (hxs.1.trans hxs.2).le hc.continuousOn
    (show cum b w x ∈ Icc (cum b v (-b)) (cum b v b) from
      ⟨h1.trans_le (h2 hxs.1).le, (h2 hxs.2).le.trans_eq h.mass⟩)
  exact ⟨y,hy⟩

theorem match_cum (x : ℝ) : cum b v (shift b w v x) = cum b w x :=
  Function.invFun_eq (h.range_sub (mem_range_self x))

theorem inverse (x : ℝ) : shift b v w (shift b w v x) = x :=
  (cum_inj h.hw h.wp b).injective ((h.symm.match_cum _).trans (h.match_cum _))

theorem fix (x : ℝ) (hx : b ≤ |x|) : shift b w v x = x :=
  (cum_inj h.hv h.vp b).injective ((h.match_cum _).trans (h.outside _ hx))

theorem fix_zero (hw : Function.Even w) (hv : Function.Even v) : shift b w v 0 = 0 := by
  have split {f : ℝ → ℝ} (hc : Continuous f) (he : Function.Even f) :
      cum b f b = cum b f 0 + cum b f 0 := by
    have heq := intervalIntegral.integral_comp_neg (a := 0) (b := b) f
    simp_rw [he _, neg_zero] at heq
    unfold cum
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
      (hc.intervalIntegrable 0 _),heq]
  apply (cum_inj h.hv h.vp b).injective
  rw [h.match_cum]
  linarith [h.mass,split h.hw hw,split h.hv hv]

theorem transfer (g : ℝ → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal (w x) * g (shift b w v x)) =
      ∫⁻ y, ENNReal.ofReal (v y) * g y := by
  have sub {f : ℝ → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x) :=
    lintegral_image_eq_lintegral_abs_deriv_mul (f := cum b f) (f' := f)
      MeasurableSet.univ (fun x _ => (cum_hasDerivAt hc b x).hasDerivWithinAt)
      (cum_inj hc hp b).injective.injOn (fun z => g (Function.invFun (cum b v) z))
  have h1 := sub h.hw h.wp
  have h2 := sub h.hv h.vp
  have eq : range (cum b w) = range (cum b v) := Subset.antisymm h.range_sub h.symm.range_sub
  simp only [image_univ,Measure.restrict_univ,eq,abs_of_pos (h.wp _)] at h1
  simp only [image_univ,Measure.restrict_univ,abs_of_pos (h.vp _),
    Function.leftInverse_invFun (cum_inj h.hv h.vp b).injective _] at h2
  exact h1.symm.trans h2

end Matching

theorem shift_smooth {U : Set E} {w v : E → ℝ → ℝ} (ho : IsOpen U)
    (hw : ∀ p ∈ U, ∀ t, ContDiffAt ℝ ∞ (Function.uncurry w) (p,t))
    (hv : ∀ p ∈ U, ∀ t, ContDiffAt ℝ ∞ (Function.uncurry v) (p,t))
    (h : ∀ p ∈ U, Matching b (w p) (v p))
    {p : E} (hp : p ∈ U) (x : ℝ) :
    ContDiffAt ℝ ∞ (fun q : E × ℝ => shift b (w q.1) (v q.1) q.2) (p,x) := by
  let y := shift b (w p) (v p) x
  let H : E × ℝ → ℝ := fun q => cum b (v q.1) q.2
  let J : E × ℝ → ℝ := fun q => Function.invFun (cum b (v q.1)) q.2
  have hd : HasDerivAt (fun t => H (p,t)) (v p y) y := cum_hasDerivAt (h p hp).hv b y
  have ht : ContDiffAt ℝ ∞ H (p,y) := cum_smooth ho hv b hp y
  have hg : ContDiffAt ℝ ∞ J (p,H (p,y)) := by
    refine solve_smooth ht hd ((h p hp).vp _).ne' ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds (ho.mem_nhds hp)] with q hq
    exact Function.leftInverse_invFun (cum_inj (h q.1 hq).hv (h q.1 hq).vp b).injective _
  rw [show H (p,y) = cum b (w p) x from (h p hp).match_cum x] at hg
  exact hg.comp (p,x) (contDiffAt_fst.prodMk (cum_smooth ho hw b hp x))

end MountainPasses.Ridge
