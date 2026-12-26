import Detours.EveryHeight
import Detours.Classify

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

structure Target (R : ℝ → ℝ) : Prop where
  cont : ContinuousOn R (Ioi 0)
  ordered : AntitoneOn R (Ioi 0)
  lower : ∀ δ > 0, 4 ≤ R δ
  rate : Subpower R

def sublinear (u : ℝ → ℝ) :=
  ∀ c : ℝ, 0 < c → ∀ᶠ t : ℝ in atTop, u t ≤ c*t

structure Growth (u : ℝ → ℝ) : Prop where
  cont : Continuous u
  nonneg : ∀ t, 0 ≤ u t
  mono : Monotone u
  slow : sublinear u

def logs (R : ℝ → ℝ) (t : ℝ) := log (R (exp (-t)))

variable {R : ℝ → ℝ}

theorem Target.pos (h : Target R) {δ : ℝ} (hd : 0 < δ) : 0 < R δ :=
  lt_of_lt_of_le (by norm_num) (h.lower δ hd)

theorem falling : Tendsto (fun t : ℝ => exp (-t)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
    Eventually.of_forall (fun _ => Real.exp_pos _)⟩

theorem Target.grows (h : Target R) : Growth (logs R) := by
  have hp (t : ℝ) : 0 < R (exp (-t)) := h.pos (Real.exp_pos _)
  refine ⟨?_,fun t => log_nonneg ((by norm_num : (1:ℝ) ≤ 4).trans
    (h.lower _ (Real.exp_pos _))),?_,?_⟩
  · exact (h.cont.comp_continuous (show Continuous (fun t : ℝ => Real.exp (-t)) by fun_prop)
      (fun _ => Real.exp_pos _)).log (fun t => (hp t).ne')
  · intro s t hst
    exact Real.log_le_log (hp _) (h.ordered (Real.exp_pos _) (Real.exp_pos _)
      (Real.exp_le_exp.mpr (neg_le_neg hst)))
  intro c hc
  filter_upwards [((h.rate c hc).comp falling).eventually (eventually_lt_nhds zero_lt_one)]
    with t ht
  change exp (-t) ^ c * R (exp (-t)) < 1 at ht
  rw [← Real.exp_mul,neg_mul,Real.exp_neg,inv_mul_eq_div,div_lt_iff₀ (Real.exp_pos _),
      one_mul,mul_comm t c] at ht
  exact (Real.log_le_iff_le_exp (hp _)).mpr ht.le

variable {u v : ℝ → ℝ}

theorem Growth.add (hu : Growth u) (hv : Growth v) :
    Growth (fun t => u t + v t) := by
  refine ⟨hu.cont.add hv.cont,fun t => add_nonneg (hu.nonneg t) (hv.nonneg t),
    fun _ _ h => add_le_add (hu.mono h) (hv.mono h),?_⟩
  intro c hc
  have h : 0 < c/2 := by positivity
  filter_upwards [hu.slow _ h,hv.slow _ h] with t ht ht'
  linarith

theorem Growth.scale (hu : Growth u) {a : ℝ} (ha : 0 < a) :
    Growth (fun t => a * u t) := by
  refine ⟨continuous_const.mul hu.cont,fun t => mul_nonneg ha.le (hu.nonneg t),
    fun _ _ h => mul_le_mul_of_nonneg_left (hu.mono h) ha.le,?_⟩
  intro c hc
  filter_upwards [hu.slow (c/a) (by positivity)] with t ht
  apply (mul_le_mul_of_nonneg_left ht ha.le).trans
  exact le_of_eq (by field_simp)

theorem combine {u : ℕ → ℝ → ℝ} (hu : ∀ i, Growth (u i)) (n : ℕ) :
    Growth (fun t => ∑ i ∈ Finset.range n, u i t) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    refine ⟨continuous_const,fun _ => le_rfl,monotone_const,?_⟩
    intro c hc
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    positivity
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hu n)

end Collection
end Detours
