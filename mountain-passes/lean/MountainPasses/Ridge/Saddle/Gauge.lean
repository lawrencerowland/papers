import MountainPasses.Ridge.Area.Ordinary

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge

/-- Radial scales in the saddle construction have logarithmic slope in
[1,2], with a uniform second derivative bound on multiplicative intervals. -/
structure Gauge (f : ℝ → ℝ) : Prop where
  smooth : ∀ {x}, 0 < x → ContDiffAt ℝ ∞ f x
  pos : ∀ {x}, 0 < x → 0 < f x
  low : ∀ {x}, 0 < x → f x ≤ x*deriv f x
  high : ∀ {x}, 0 < x → x*deriv f x ≤ 2*f x
  second : ∀ {x}, 0 < x → x^2 * |deriv (deriv f) x| ≤ 8*f x

def inverse (f : ℝ → ℝ) := Function.invFunOn f (Ioi 0)

namespace Gauge
variable {f : ℝ → ℝ} (h : Gauge f) {x y : ℝ}
include h

theorem dpos (hx : 0 < x) : 0 < deriv f x :=
  pos_of_mul_pos_right ((h.pos hx).trans_le (h.low hx)) hx.le

theorem d (hx : 0 < x) : HasDerivAt f (deriv f x) x :=
  ((h.smooth hx).differentiableAt (by simp)).hasDerivAt

theorem dsmooth (hx : 0 < x) : ContDiffAt ℝ ∞ (deriv f) x := by
  have hc : ContDiffOn ℝ ∞ f (Ioi 0) :=
    fun _ hh => (h.smooth hh).contDiffWithinAt
  exact ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hc).2.contDiffAt
    (isOpen_Ioi.mem_nhds hx)

theorem cont : ContinuousOn f (Ioi 0) :=
  fun _ hx => (h.smooth hx).continuousAt.continuousWithinAt

theorem strict : StrictMonoOn f (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _) h.cont fun _ hx => h.dpos (interior_subset hx)

theorem chord (hx : 0 < x) (hxy : x ≤ y) : y*f x ≤ x*f y := by
  have g : ∀ t > 0, HasDerivAt (fun r => f r / r) ((deriv f t*t - f t*1)/t^2) t :=
    fun _ ht => (h.d ht).div (hasDerivAt_id' _) ht.ne'
  have hm : MonotoneOn (fun r => f r/r) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun _ ht => (g _ ht).continuousAt.continuousWithinAt)
      (fun _ ht => (g _ (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(g _ ht').deriv]
    exact div_nonneg (by linarith [h.low ht']) (sq_nonneg _)
  have he := (div_le_div_iff₀ hx (hx.trans_le hxy)).mp (hm hx (hx.trans_le hxy) hxy)
  linarith

theorem quad (hx : 0 < x) (hxy : x ≤ y) : x^2*f y ≤ y^2*f x := by
  have g : ∀ t > 0, HasDerivAt (fun r => f r / r^2)
      ((deriv f t*t^2 - f t*(2*t))/(t^2)^2) t := by
    intro t ht
    exact (h.d ht).div (show HasDerivAt (fun u : ℝ => u^2) (2*t) t by
      simpa using (hasDerivAt_id' t).pow 2) (pow_ne_zero _ ht.ne')
  have hm : AntitoneOn (fun r => f r/r^2) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
      (fun _ ht => (g _ ht).continuousAt.continuousWithinAt)
      (fun _ ht => (g _ (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(g _ ht').deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [mul_le_mul_of_nonneg_left (h.high ht') ht'.le]) (sq_nonneg _)
  have he := (div_le_div_iff₀ (sq_pos_of_pos (hx.trans_le hxy)) (sq_pos_of_pos hx)).mp
    (hm hx (hx.trans_le hxy) hxy)
  linarith

theorem onto (hy : 0 < y) : y ∈ f '' Ioi 0 := by
  have hp := h.pos one_pos
  let a := min 1 (y/f 1)
  let b := max 1 (y/f 1)
  have ha : 0 < a := lt_min one_pos (div_pos hy hp)
  have ha' : a ≤ 1 := min_le_left _ _
  have hb : 1 ≤ b := le_max_left _ _
  have hl : f a ≤ y := by
    linarith [h.chord ha ha', (le_div_iff₀ hp).mp (show a ≤ y/f 1 from min_le_right _ _)]
  have hu : y ≤ f b := by
    linarith [h.chord one_pos hb, (div_le_iff₀ hp).mp (show y/f 1 ≤ b from le_max_right _ _)]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (ha'.trans hb)
    (h.cont.mono (fun _ ht => ha.trans_le ht.1)) (show y ∈ Icc (f a) (f b) from ⟨hl,hu⟩)
  exact ⟨t,ha.trans_le ht.1,he⟩

theorem inv_pos (hy : 0 < y) : 0 < inverse f y :=
  (Function.invFunOn_pos (h.onto hy)).1
theorem right (hy : 0 < y) : f (inverse f y) = y :=
  (Function.invFunOn_pos (h.onto hy)).2
theorem left (hx : 0 < x) : inverse f (f x) = x :=
  h.strict.injOn (h.inv_pos (h.pos hx)) hx (h.right (h.pos hx))

theorem inv_smooth (hy : 0 < y) : ContDiffAt ℝ ∞ (inverse f) y := by
  let g := fun q : ℝ × ℝ => f q.2
  have hp := h.inv_pos hy
  have hg : ContDiffAt ℝ ∞ g (0,inverse f y) := (h.smooth hp).comp (f := Prod.snd) (0,inverse f y) contDiffAt_snd
  have hi : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => inverse f q.2) (0,f (inverse f y)) := by
    refine solve_smooth (f := g) (x := inverse f y) hg (h.d hp) (h.dpos hp).ne' ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (lt_mem_nhds hp)] with z hz
    exact h.left hz
  rw [h.right hy] at hi
  exact hi.comp y (contDiffAt_const.prodMk contDiffAt_id)

theorem inv_d (hy : 0 < y) :
    HasDerivAt (inverse f) (deriv f (inverse f y))⁻¹ y := by
  refine HasDerivAt.of_local_left_inverse (h.inv_smooth hy).continuousAt
    (h.d (h.inv_pos hy)) (h.dpos (h.inv_pos hy)).ne' ?_
  filter_upwards [lt_mem_nhds hy] with z hz
  exact h.right hz

end Gauge
end MountainPasses.Ridge
