import MountainPasses.Ridge.Saddle.Power

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

def Y (f : ℝ → ℝ) (v s : ℝ) := inverse (fun h => Q f h v) s

variable (g : FiniteScale f) {s r : ℝ}
include g

theorem Q_radial (hh : 0 < h) (hv : v < 9) :
    ContDiffAt ℝ ∞ (fun x => Q f x v) h :=
  (Q_sm g hh hv).comp (f := fun x => (x,v)) (g := Function.uncurry (Q f)) h (contDiffAt_id.prodMk contDiffAt_const)

theorem Q_mono (hv : v < 9) : StrictMonoOn (fun x => Q f x v) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _) (fun _ hx =>
    (Q_radial g hx hv).continuousAt.continuousWithinAt)
    (fun _ hx => Q_dpos g (interior_subset hx) hv)

theorem Q_onto (hv : v < 9) (hs : 0 < s) :
    s ∈ (fun x => Q f x v) '' Ioi 0 := by
  by_cases hx : 1 ≤ v
  · have ht := tau_pos (by linarith : -8 < 1-v)
    refine ⟨inverse (A f) s * tau (1-v),mul_pos (g.A_gauge.inv_pos hs) ht,?_⟩
    dsimp only
    rw [at_seam (show 31/32 ≤ v by linarith),mul_div_cancel_right₀ _ ht.ne',g.A_gauge.right hs]
  have hv' := le_of_not_ge hx
  let l := inverse (B f) (s/2)
  let b := inverse (A f) s * 2
  have hl : 0 < l := g.B_gauge.inv_pos (half_pos hs)
  have hb : 0 < b := mul_pos (g.A_gauge.inv_pos hs) (by norm_num)
  have h1 := (Q_bounds g hl hv').2
  rw [show B f l = s/2 from g.B_gauge.right (half_pos hs)] at h1
  have h2 := (Q_bounds g hb hv').1
  rw [show b/2 = inverse (A f) s from mul_div_cancel_right₀ _ two_ne_zero,
    g.A_gauge.right hs] at h2
  have hlb : l ≤ b := le_of_not_gt fun hbl =>
    (show Q f l v ≤ Q f b v by linarith).not_gt ((Q_mono g hv) hb hl hbl)
  have hc : ContinuousOn (fun x => Q f x v) (Icc l b) := fun x hh =>
    (Q_radial g (hl.trans_le hh.1) hv).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hlb hc
    (show s ∈ Icc (Q f l v) (Q f b v) from ⟨by linarith,h2⟩)
  exact ⟨x,hl.trans_le hx.1,he⟩

theorem Y_pos (hv : v < 9) (hs : 0 < s) : 0 < Y f v s :=
  (Function.invFunOn_pos (Q_onto g hv hs)).1

theorem Q_Y (hv : v < 9) (hs : 0 < s) : Q f (Y f v s) v = s :=
  (Function.invFunOn_pos (Q_onto g hv hs)).2

theorem Y_Q (hv : v < 9) (hh : 0 < h) : Y f v (Q f h v) = h :=
  (Q_mono g hv).injOn (Y_pos g hv (Q_pos g hh hv)) hh (Q_Y g hv (Q_pos g hh hv))

theorem Y_smooth (hv : v < 9) (hs : 0 < s) :
    ContDiffAt ℝ ∞ (Function.uncurry (Y f)) (v,s) := by
  have hh := Y_pos g hv hs
  let F : ℝ × ℝ → ℝ := fun p => Q f p.2 p.1
  have hf : ContDiffAt ℝ ∞ F (v,Y f v s) :=
    (Q_sm g hh hv).comp (f := fun p : ℝ × ℝ => (p.2,p.1)) (g := Function.uncurry (Q f)) (v,Y f v s)
      (contDiffAt_snd.prodMk contDiffAt_fst)
  have ht : ContDiffAt ℝ ∞ (Function.uncurry (Y f)) (v,Q f (Y f v s) v) := by
    refine solve_smooth (f := F) (x := Y f v s) hf
      ((Q_radial g hh hv).differentiableAt (by simp)).hasDerivAt (Q_dpos g hh hv).ne' ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds (gt_mem_nhds hv),
      continuousAt_snd.preimage_mem_nhds (lt_mem_nhds hh)] with p hp hq
    exact Y_Q g hp hq
  rwa [Q_Y g hv hs] at ht

theorem Y_d (hv : v < 9) (hs : 0 < s) :
    HasDerivAt (Y f v) (deriv (fun x => Q f x v) (Y f v s))⁻¹ s := by
  have hh := Y_pos g hv hs
  refine HasDerivAt.of_local_left_inverse (f := fun x => Q f x v)
    ((Y_smooth g hv hs).comp (f := fun x => (v,x)) (g := Function.uncurry (Y f)) s
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
    ((Q_radial g hh hv).differentiableAt (by simp)).hasDerivAt
    (Q_dpos g hh hv).ne' ?_
  filter_upwards [lt_mem_nhds hs] with t ht
  exact Q_Y g hv ht

theorem Y_dpos (hv : v < 9) (hs : 0 < s) : 0 < deriv (Y f v) s := by
  rw [(Y_d g hv hs).deriv]
  exact inv_pos.mpr (Q_dpos g (Y_pos g hv hs) hv)

theorem Y_le (hv : v < 9) (hs : 0 < s) (hh : 0 < h) :
    Y f v s ≤ h ↔ s ≤ Q f h v := by
  simpa only [Q_Y g hv hs] using ((Q_mono g hv).le_iff_le (Y_pos g hv hs) hh).symm

theorem Y_flank (hv : v < 9) (hs : 0 < s) (ht : 31/32 ≤ v) :
    Y f v s = f (√s) * ((9-v)/8) := by
  have hq := Q_Y g hv hs
  rw [at_seam ht,A] at hq
  have ht' := tau_pos (show -8 < 1-v by linarith)
  have ha := div_pos (Y_pos g hv hs) ht'
  have he : (√s) = inverse f (Y f v s / tau (1-v)) := by
    exact (congrArg Real.sqrt hq.symm).trans (Real.sqrt_sq (g.inv_pos ha).le)
  rw [he,g.right ha, show (9-v)/8 = tau (1-v) by unfold tau; ring,
    div_mul_cancel₀ _ ht'.ne']

theorem Y_size (hv : v < 9) (hs : 0 < s) : Y f v s ≤ 2 * f (√s) := by
  have hp := g.pos (Real.sqrt_pos.mpr hs)
  rcases le_total v 1 with hl|hl
  · rw [Y_le g hv hs (by positivity)]
    have hi := (Q_bounds g (show 0 < 2*f (√s) by positivity) hl).1
    rw [mul_div_cancel_left₀ _ two_ne_zero,A,g.left (Real.sqrt_pos.mpr hs),Real.sq_sqrt hs.le] at hi
    exact hi
  rw [Y_flank g hv hs (by linarith)]
  nlinarith

end MountainPasses.Ridge.Sector
