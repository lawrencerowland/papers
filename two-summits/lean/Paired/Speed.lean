import Paired.Shear
/-! The change is orientation preserving in every column. On the
two steepest ramps the lost speed is at most (4/5) D', strictly below one. -/
noncomputable section
open Set Real Filter Topology TwoSummits
open scoped ContDiff
namespace Paired.Third
open Sard
variable {a b x y d : ℝ}

theorem bump_deriv {f : ℝ → ℝ} (hab : a < b) (hy : y ∈ Icc a b)
    (he : EqOn (bump x) f (Icc a b)) (hf : HasDerivAt f d y) : deriv (bump x) y = d := by
  have hu := uniqueDiffOn_Icc hab y hy
  rw [← ((bump_col x).differentiable (by simp) y).derivWithin hu]
  exact (hf.hasDerivWithinAt.congr (fun _ ht => he ht) (he hy)).derivWithin hu

theorem near_speed (hx : x ∈ active) (hy : y ∈ Icc (-2:ℝ) (-1)) :
    0 ≤ deriv (bump x) y := by
  let f := fun u => 800*ramp (-2) (-1) u * (1-(x+ramp (-2) (-1) u)^2/80)
  have hf : ContDiff ℝ ∞ f := by unfold f;fun_prop
  have hd : ContDiff ℝ ∞ (change x ∘ f) := by
    have hg := G_smooth
    unfold change Function.comp
    fun_prop
  have he : EqOn (bump x) (change x ∘ f) (Icc (-2) (-1)) :=
    fun _ h => congrArg (change x) (on_near hx h)
  rw [bump_deriv (by norm_num) hy he ((hd.differentiable (by simp)) y).hasDerivAt]
  exact ((change_mono x).comp (near_mono hx)).deriv_nonneg

theorem lower_formula (hx : x ∈ active) :
    EqOn (bump x) (fun y => χ x * (1/10+2/5*D (15/4-2*y))) (Icc (11/8) (15/8)) := by
  intro y hy
  rw [bump,change,last hx (by linarith [hy.1]),← lower_R hy,segment,ramp,
    show (y-11/8)/(15/8-11/8) = 1-(15/4-2*y) by ring,step_flip,
    show 710+(360-710)*(1-smoothTransition (15/4-2*y)) = 360+350*smoothTransition (15/4-2*y)
      by ring,G_upper]

theorem tail_formula (hx : x ∈ active) :
    EqOn (bump x) (fun y => χ x * (1/10*D (16-8*y))) (Icc (15/8) 2) := by
  intro y hy
  rw [bump,change,last hx (by linarith [hy.1]),← tail_R hy,segment,ramp,
    show (y-15/8)/(2-15/8) = 1-(16-8*y) by ring,step_flip,
    show 360+(0-360)*(1-smoothTransition (16-8*y)) = 360*smoothTransition (16-8*y)
      by ring,G_lower]

theorem limited (x u : ℝ) : χ x * deriv D u < 5/4 :=
  (mul_le_of_le_one_left (D_speed u).1 (χ_range x).2).trans_lt (D_speed u).2

theorem bump_speed (hx : x ∈ active) (hy : y ∈ strip) : -1 < deriv (bump x) y := by
  rcases le_total y (-1) with h|h
  · exact (by norm_num : (-1:ℝ) < 0).trans_le (near_speed hx ⟨hy.1,h⟩)
  rcases le_total y (11/8) with hh|hh
  · have he : EqOn (bump x) (fun _ => χ x*(1/2)) (Icc (-1) (11/8)) := fun _ => plateau hx
    rw [bump_deriv (by norm_num) ⟨h,hh⟩ he (hasDerivAt_const _ _)]
    norm_num
  rcases le_total y (15/8) with hl|hl
  · have hu := ((hasDerivAt_id' y).const_mul 2).const_sub (15/4)
    have hd := ((D_smooth.differentiable (by simp)) (15/4-2*y)).hasDerivAt.comp y hu
    rw [bump_deriv (by norm_num) ⟨hh,hl⟩ (lower_formula hx)
      (((hd.const_mul (2/5)).const_add (1/10)).const_mul (χ x))]
    linarith [limited x (15/4-2*y)]
  have hu := ((hasDerivAt_id' y).const_mul 8).const_sub 16
  have hd := ((D_smooth.differentiable (by simp)) (16-8*y)).hasDerivAt.comp y hu
  rw [bump_deriv (by norm_num) ⟨hl,hy.2⟩ (tail_formula hx)
    ((hd.const_mul (1/10)).const_mul (χ x))]
  linarith [limited x (16-8*y)]

theorem Y_speed (x y : ℝ) : 0 < deriv (Y x) y := by
  by_cases hx : x ∈ active
  · by_cases hy : y ∈ strip
    · have he : deriv (Y x) y = 1 + deriv (bump x) y :=
        ((hasDerivAt_id' y).add ((bump_col x).differentiable (by simp) y).hasDerivAt).deriv
      rw [he];linarith [bump_speed hx hy]
    have he : Y x =ᶠ[𝓝 y] (fun u => u) := by
      filter_upwards [(show IsClosed strip from isClosed_Icc).isOpen_compl.mem_nhds
        (show y ∈ stripᶜ from hy)] with u hu
      exact edge x (by by_contra! hn;exact hu ⟨hn.1.le,hn.2.le⟩)
    rw [he.deriv_eq,(hasDerivAt_id' y).deriv]
    norm_num
  rw [show Y x = (fun u => u) from funext (off hx),(hasDerivAt_id' y).deriv]
  norm_num

theorem Y_mono (x : ℝ) : StrictMono (Y x) := strictMono_of_deriv_pos (Y_speed x)

theorem Y_onto (x : ℝ) : Function.Surjective (Y x) := by
  intro y
  by_cases hy : y ∈ strip
  · obtain ⟨z,_,he⟩ := intermediate_value_Icc (by norm_num : (-2:ℝ) ≤ 2)
      (Y_smooth x).continuous.continuousOn
      (show y ∈ Icc (Y x (-2)) (Y x 2) from by
        rw [edge x (Or.inl le_rfl),edge x (Or.inr le_rfl)];exact hy)
    exact ⟨z,he⟩
  exact ⟨y,edge _ (by by_contra! hn;exact hy ⟨hn.1.le,hn.2.le⟩)⟩

end Paired.Third
