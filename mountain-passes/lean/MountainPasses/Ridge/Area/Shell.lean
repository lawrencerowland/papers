import MountainPasses.Ridge.Area.EqualMass
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge
namespace Shell

def cutoff (s : ℝ) := smoothTransition ((s-1/16)*8)
def sigma (c s : ℝ) := s+(1-c)*((1-s)*cutoff s)
def weight (c s : ℝ) := 1+(1-c)*(-cutoff s+(1-s)*deriv cutoff s)
def rho (c : ℝ) := Function.invFun (sigma c)

variable {c s : ℝ}

theorem cutoff_sm : ContDiff ℝ ∞ cutoff := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold cutoff
  fun_prop

theorem sigma_sm : ContDiff ℝ ∞ (Function.uncurry sigma) := by
  have hs := cutoff_sm
  unfold Function.uncurry sigma
  fun_prop

theorem weight_sm : ContDiff ℝ ∞ (Function.uncurry weight) := by
  have hs := cutoff_sm
  have ht : ContDiff ℝ ∞ (deriv cutoff) := (hs.of_le (by simp : ∞+1 ≤ (∞ : WithTop ℕ∞))).deriv'
  unfold Function.uncurry weight
  fun_prop

theorem sigma_deriv (c s : ℝ) : HasDerivAt (sigma c) (weight c s) s := by
  have hd := (cutoff_sm.differentiable (by simp) s).hasDerivAt
  simpa [sigma,weight,id,neg_add_eq_sub] using (hasDerivAt_id' s).add
    ((((hasDerivAt_id' s).const_sub 1).mul hd).const_mul (1-c))

theorem outer {s : ℝ} (hs : 1/4 ≤ s) : cutoff s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem sigma_hi (c : ℝ) (hs : 1/4 ≤ s) : sigma c s = 1-c*(1-s) := by
  rw [sigma,outer hs]
  ring

theorem sigma_lo (c : ℝ) (hs : s ≤ 1/16) : sigma c s = s := by
  rw [sigma,cutoff,smoothTransition.zero_of_nonpos (by linarith),mul_zero,mul_zero,add_zero]

@[simp] theorem sigma_one (c : ℝ) : sigma c 1 = 1 := by simp [sigma]
@[simp] theorem sigma_zero (c : ℝ) : sigma c 0 = 0 := sigma_lo _ (by norm_num)

theorem weight_hi (c : ℝ) (hs : 1/4 ≤ s) : weight c s = c := by
  have hn : cutoff =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [lt_mem_nhds (show (3/16 : ℝ) < s by linarith)] with t ht
    exact smoothTransition.one_of_one_le (by linarith)
  rw [weight,outer hs,hn.deriv_eq,deriv_const]
  ring

theorem weight_le (hc : c ∈ Ioo (0:ℝ) 1) (s : ℝ) : c ≤ weight c s := by
  rcases le_or_gt (1/4 : ℝ) s with h|h
  · exact (weight_hi c h).ge
  have hm : Monotone cutoff := fun x y hxy => smoothTransition.monotone
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hxy (1/16)) (by norm_num))
  have ht : -1 ≤ -cutoff s + (1-s)*deriv cutoff s := by
    have hle : cutoff s ≤ 1 := smoothTransition.le_one _
    linarith [mul_nonneg (show 0 ≤ 1-s by linarith) (hm.deriv_nonneg (x := s))]
  unfold weight
  nlinarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hc.2.le)]

theorem weight_pos (hc : c ∈ Ioo (0:ℝ) 1) (s : ℝ) : 0 < weight c s :=
  hc.1.trans_le (weight_le hc s)

theorem sigma_strict (hc : c ∈ Ioo (0:ℝ) 1) : StrictMono (sigma c) :=
  strictMono_of_deriv_pos fun x => (sigma_deriv c x).deriv.symm ▸ weight_pos hc x

theorem sigma_positive (hc : c ∈ Ioo (0:ℝ) 1) (hs : 0 < s) : 0 < sigma c s :=
  (sigma_zero c).symm.trans_lt (sigma_strict hc hs)

theorem sigma_surj (hc : c ∈ Ioo (0:ℝ) 1) : Function.Surjective (sigma c) := by
  intro y
  have cont : Continuous (sigma c) :=
    continuous_iff_continuousAt.mpr fun s => (sigma_deriv c s).continuousAt
  let l := min y 0
  let r := max 1 (1 + (y-1)/c)
  have hl : l ≤ 0 := min_le_right _ _
  have hr : 1 ≤ r := le_max_left _ _
  have he : y ≤ sigma c r := by
    rw [sigma_hi c (by linarith)]
    have ht : (y-1)/c ≤ r-1 := by linarith [show 1+(y-1)/c ≤ r from le_max_right _ _]
    linarith [(div_le_iff₀ hc.1).mp ht]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show l ≤ r by linarith) cont.continuousOn
    (show y ∈ Icc (sigma c l) (sigma c r) from
      ⟨(sigma_lo c (show l ≤ 1/16 by linarith)).trans_le (min_le_left _ _),he⟩)
  exact ⟨x,hx⟩

theorem rho_sigma (hc : c ∈ Ioo (0:ℝ) 1) (s : ℝ) : rho c (sigma c s) = s :=
  Function.leftInverse_invFun (sigma_strict hc).injective s
theorem sigma_rho (hc : c ∈ Ioo (0:ℝ) 1) (s : ℝ) : sigma c (rho c s) = s :=
  Function.invFun_eq (sigma_surj hc s)

theorem rho_smooth (hc : c ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry rho) (c,s) := by
  have ht : ContDiffAt ℝ ∞ (Function.uncurry rho) (c,sigma c (rho c s)) := by
    refine solve_smooth (f := Function.uncurry sigma) (x := rho c s)
      sigma_sm.contDiffAt (sigma_deriv c _) (weight_pos hc _).ne' ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hc)] with z hz
    exact rho_sigma hz _
  rwa [sigma_rho hc] at ht

end Shell
end MountainPasses.Ridge
