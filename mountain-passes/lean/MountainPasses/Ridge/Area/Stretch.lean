import MountainPasses.Ridge.Area.Shell

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge
namespace Shell

def factor (c s : ℝ) := if s = 0 then 1 else √(sigma c s / s)
def expand (c : ℝ) (z : ℂ) := factor c (‖z‖^2) • z
def shrink (c : ℝ) (z : ℂ) := (factor c (rho c (‖z‖^2)))⁻¹ • z
def density (c : ℝ) (z : ℂ) := weight c (‖z‖^2)

variable {c s : ℝ}

theorem factor_lo (c : ℝ) (hs : s ≤ 1/16) : factor c s = 1 := by
  by_cases hz : s = 0
  · simp [factor,hz]
  rw [factor,if_neg hz,sigma_lo _ hs,div_self hz,Real.sqrt_one]

theorem factor_pos (hc : c ∈ Ioo (0:ℝ) 1) (s : ℝ) : 0 < factor c s := by
  rcases le_or_gt s (1/16) with hs|hs
  · rw [factor_lo c hs];exact one_pos
  have hp : 0 < s := by linarith
  rw [factor,if_neg hp.ne']
  exact Real.sqrt_pos.mpr (div_pos (sigma_positive hc hp) hp)

theorem factor_sm (hc : c ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry factor) (c,s) := by
  rcases lt_or_ge s (1/16) with hs|hs
  · apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.preimage_mem_nhds (gt_mem_nhds hs)] with z hz
    exact factor_lo _ (le_of_lt hz)
  have hp : 0 < s := by linarith
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => sigma q.1 q.2 / q.2) (c,s) :=
    sigma_sm.contDiffAt.div contDiffAt_snd hp.ne'
  apply (hd.sqrt (div_pos (sigma_positive hc hp) hp).ne').congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.preimage_mem_nhds (lt_mem_nhds hp)] with z hz
  exact if_neg (ne_of_gt hz)

theorem factor_sq (hc : c ∈ Ioo (0:ℝ) 1) (hs : 0 ≤ s) :
    (factor c s)^2 * s = sigma c s := by
  rcases hs.eq_or_lt with h|h
  · simp [← h]
  rw [factor,if_neg h.ne',Real.sq_sqrt (div_nonneg (sigma_positive hc h).le h.le),
    div_mul_cancel₀ _ h.ne']

theorem norm_expand (hc : c ∈ Ioo (0:ℝ) 1) (z) :
    ‖expand c z‖^2 = sigma c (‖z‖^2) := by
  rw [expand,norm_smul,Real.norm_eq_abs,abs_of_pos (factor_pos hc _),mul_pow,
    factor_sq hc (sq_nonneg _)]

theorem rho_nn (hc : c ∈ Ioo (0:ℝ) 1) (hs : 0 ≤ s) : 0 ≤ rho c s := by
  rw [← (sigma_strict hc).le_iff_le,sigma_zero,sigma_rho hc]
  exact hs

theorem norm_shrink (hc : c ∈ Ioo (0:ℝ) 1) (z) :
    ‖shrink c z‖^2 = rho c (‖z‖^2) := by
  rw [shrink,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (factor_pos hc _)),
    mul_pow,inv_pow,inv_mul_eq_div,div_eq_iff (pow_ne_zero _ (factor_pos hc _).ne'),
    mul_comm (rho c _),factor_sq hc (rho_nn hc (sq_nonneg _)), sigma_rho hc]

theorem shrink_expand (hc : c ∈ Ioo (0:ℝ) 1) (z) : shrink c (expand c z) = z := by
  rw [shrink,norm_expand hc,rho_sigma hc,expand,inv_smul_smul₀ (factor_pos hc _).ne']

theorem expand_shrink (hc : c ∈ Ioo (0:ℝ) 1) (z) : expand c (shrink c z) = z := by
  rw [expand,norm_shrink hc,shrink,smul_inv_smul₀ (factor_pos hc _).ne']

theorem expand_low (c : ℝ) {z : ℂ} (hz : ‖z‖^2 ≤ 1/16) : expand c z = z := by
  rw [expand,factor_lo _ hz,one_smul]

theorem in_disc_iff (z : ℂ) : z ∈ disc ↔ ‖z‖^2 ≤ 1 := by
  simp only [disc,mem_closedBall,dist_zero_right]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

theorem expand_disc (hc : c ∈ Ioo (0:ℝ) 1) (z) : expand c z ∈ disc ↔ z ∈ disc := by
  rw [in_disc_iff,in_disc_iff,norm_expand hc]
  exact (show sigma c (‖z‖^2) ≤ 1 ↔ ‖z‖^2 ≤ 1 by
    simpa only [sigma_one] using ((sigma_strict hc).le_iff_le (a := ‖z‖^2) (b := 1)))

theorem joint_sq : ContDiff ℝ ∞ (fun q : ℝ × ℂ => (q.1, ‖q.2‖^2)) := by
  exact contDiff_fst.prodMk (contDiff_snd.norm_sq (𝕜 := ℝ))

theorem expand_sm (hc : c ∈ Ioo (0:ℝ) 1) (z : ℂ) :
    ContDiffAt ℝ ∞ (Function.uncurry expand) (c,z) :=
  ((factor_sm hc (‖z‖^2)).comp (g := Function.uncurry factor) (c,z) joint_sq.contDiffAt).smul contDiffAt_snd

theorem shrink_sm (hc : c ∈ Ioo (0:ℝ) 1) (z : ℂ) :
    ContDiffAt ℝ ∞ (Function.uncurry shrink) (c,z) := by
  have hr := (rho_smooth hc (‖z‖^2)).comp (c,z) joint_sq.contDiffAt
  have hf := (factor_sm hc (rho c (‖z‖^2))).comp (c,z) (contDiffAt_fst.prodMk hr)
  exact (hf.inv (factor_pos hc _).ne').smul contDiffAt_snd

theorem density_sm : ContDiff ℝ ∞ (Function.uncurry density) :=
  weight_sm.comp joint_sq

end Shell
end MountainPasses.Ridge
