import MountainPasses.Ridge.Saddle.SaddleRegular
import Mathlib.Analysis.Calculus.DSlope

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

variable {d s c : ℝ} {z : ℂ}

/-- The squared radius giving the signed saddle height when multiplied
by cos(2φ). On a zero ray use the removable value. -/
def W (f : ℝ → ℝ) (d s : ℝ) :=
  if d = 0 then f (√s) * (18/π/8) else level f d s / d

theorem W_level (f : ℝ → ℝ) (d s : ℝ) : W f d s * d = level f d s := by
  by_cases hd : d = 0
  · simp [hd]
  rw [W,if_neg hd,div_mul_cancel₀ _ hd]

theorem W_neg (f : ℝ → ℝ) (d s : ℝ) : W f (-d) s = W f d s := by
  by_cases hd : d = 0
  · simp [hd]
  rw [W,if_neg (neg_ne_zero.mpr hd),level_neg,neg_div_neg_eq,W,if_neg hd]

theorem arcsin_slope : dslope arcsin (0:ℝ) 0 = 1 := by
  simp [dslope_same,deriv_arcsin]

theorem arcsin_slope_cont : ContinuousAt (dslope arcsin (0:ℝ)) 0 :=
  continuousAt_dslope_same.mpr (Real.hasDerivAt_arcsin (by norm_num) zero_ne_one).differentiableAt

variable (g : FiniteScale f)
include g

theorem W_eq (hs : 0 < s) (ht : 31/32 < turn |d|) :
    W f d s = f (√s)*(18/π/8)*dslope arcsin 0 d := by
  by_cases hd : d = 0
  · rw [hd,W,if_pos rfl,arcsin_slope,mul_one]
  obtain ⟨hl,hu⟩ := flank_range ht
  rw [W,if_neg hd,level_flank g hs hl.le hu.le,dslope_of_ne _ hd,slope_def_field,arcsin_zero]
  ring

theorem W_cont (d : ℝ) (hs : 0 < s) :
    ContinuousAt (Function.uncurry (W f)) (d,s) := by
  by_cases hd : d = 0
  · subst d
    have ht : ContinuousAt (fun p : ℝ × ℝ => turn |p.1|) (0,s) :=
      turn_cont.continuousAt.comp continuousAt_fst.abs
    have hx : 31/32 < turn |(0:ℝ)| := by rw [abs_zero,turn_zero];norm_num
    have hc := (g.smooth (Real.sqrt_pos.mpr hs)).continuousAt.comp (x := (0,s))
      (f := fun p : ℝ × ℝ => √p.2) continuousAt_snd.sqrt
    apply ((hc.mul continuousAt_const).mul
      (arcsin_slope_cont.comp (f := Prod.fst) (x := (0,s)) continuousAt_fst)).congr_of_eventuallyEq
    filter_upwards [ht.preimage_mem_nhds (lt_mem_nhds hx),
      continuousAt_snd.preimage_mem_nhds (lt_mem_nhds hs)] with p hp hh
    exact W_eq g hh hp
  apply ((level_sm g d hs).continuousAt.div continuousAt_fst hd).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds (eventually_ne_nhds hd)] with p hp
  exact if_neg hp

theorem W_pos (d : ℝ) (hs : 0 < s) : 0 < W f d s := by
  have hp {u : ℝ} (hu : 0 < u) : 0 < W f u s := by
    rw [W,if_neg hu.ne']
    exact div_pos (level_pos g hu hs) hu
  rcases lt_trichotomy d 0 with hd|hd|hd
  · rw [← W_neg];exact hp (neg_pos.mpr hd)
  · rw [hd,W,if_pos rfl]
    exact mul_pos (g.pos (sqrt_pos.mpr hs)) (by positivity)
  exact hp hd

theorem W_deriv (d : ℝ) (hs : 0 < s) :
    DifferentiableAt ℝ (W f d) s ∧ 0 < deriv (W f d) s := by
  have hp {u : ℝ} (hu : 0 < u) :
      DifferentiableAt ℝ (W f u) s ∧ 0 < deriv (W f u) s := by
    have he : W f u = fun t => level f u t / u := funext fun _ => if_neg hu.ne'
    have hc : DifferentiableAt ℝ (level f u) s :=
      Jet.d ((level_sm g u hs).comp (g := Function.uncurry (level f)) (f := fun t => (u,t))
        s (contDiffAt_const.prodMk contDiffAt_id))
    have hq := hc.hasDerivAt.div_const u
    rw [he,hq.deriv]
    exact ⟨hq.differentiableAt,div_pos (level_deriv g hu hs) hu⟩
  rcases lt_trichotomy d 0 with hd|hd|hd
  · rw [show W f d = W f (-d) from funext fun _ => (W_neg _ _ _).symm]
    exact hp (neg_pos.mpr hd)
  · subst d
    have he : W f 0 = fun t => f (√t)*(18/π/8) := funext fun _ => if_pos rfl
    have hq := ((g.d (sqrt_pos.mpr hs)).comp s (Real.hasDerivAt_sqrt hs.ne')).mul_const (18/π/8)
    have ht := g.dpos (sqrt_pos.mpr hs)
    rw [he]
    refine ⟨hq.differentiableAt,?_⟩
    erw [hq.deriv]
    positivity
  exact hp hd

theorem W_bound : ∃ C : ℝ, 0 < C ∧ ∀ d s, 0 < s → W f d s ≤ C*f (√s) := by
  have hc : ContinuousAt (fun x : ℝ => turn |x|) 0 := turn_cont.continuousAt.comp continuousAt_id.abs
  have ht : 31/32 < turn |(0:ℝ)| := by rw [abs_zero,turn_zero];norm_num
  have ha : dslope arcsin (0:ℝ) 0 < 2 := by rw [arcsin_slope];norm_num
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hc.preimage_mem_nhds (lt_mem_nhds ht))
      (arcsin_slope_cont.preimage_mem_nhds (gt_mem_nhds ha)))
  refine ⟨max (2/δ) (2*(18/π/8)),by positivity,fun d s hs => ?_⟩
  have hf := g.pos (sqrt_pos.mpr hs)
  rcases lt_or_ge |d| δ with hd|hd
  · have hm := h (show d ∈ ball (0:ℝ) δ by simpa using hd)
    rw [W_eq g hs hm.1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hf.le)
    have hh : dslope arcsin 0 d < 2 := hm.2
    exact (mul_le_mul_of_nonneg_left hh.le (by positivity)).trans_eq (by ring)
  have hm := level_size g hs d
  rw [← W_level,abs_mul,abs_of_pos (W_pos g d hs)] at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
  exact (mul_le_mul_of_nonneg_left hd (W_pos g d hs).le).trans hm

end MountainPasses.Ridge.Sector
