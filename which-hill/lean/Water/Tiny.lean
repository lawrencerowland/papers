import Water.Bump

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses
open scoped ContDiff
open Probe
namespace Hills

/-! Adding a smaller perturbation inside a constant region.
To avoid losses on iteration, keep the stronger one-ended estimate
at every point where the Hessian vanishes. -/

def Quiet (u : ℂ → ℝ) (a : ℝ) := ∀ z : ℂ, ‖z‖ < a → u z = u 0

structure Tiny (σ : ℝ → ℝ) (u : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  outside : ∀ z : ℂ, 1/32 ≤ ‖z‖ → u z = 0
  bounded : ∀ z : ℂ, ‖H2 u z‖ ≤ 1/8
  mod : ∀ x y : ℂ, dist x y ≤ 1 → ‖H2 u x - H2 u y‖ ≤ 2*σ (dist x y)
  half : ∀ x y : ℂ, dist x y ≤ 1 → H2 u y = 0 → ‖H2 u x‖ ≤ σ (dist x y)
  core : ∃ a > 0, Quiet u a

variable {u v : ℂ → ℝ} {x y : ℂ} {r d C : ℝ} {σ : ℝ → ℝ}

theorem zero_tiny (hw : Modulus σ) : Tiny σ 0 := by
  have hz : ∀ z, H2 (0 : ℂ → ℝ) z = 0 := fun _ =>
    jet_locally_const (d := 0) EventuallyEq.rfl _ (by norm_num)
  refine ⟨contDiff_const,fun _ _ => rfl,fun z => by rw [hz]; norm_num,?_,?_,
    1,one_pos,fun _ _ => rfl⟩
  · intro x y h
    rw [hz,hz,sub_zero,norm_zero]
    exact mul_nonneg (by norm_num) (dist_nonneg.trans (hw.id_le ⟨dist_nonneg,h⟩))
  intro x y h _
  rw [hz,norm_zero]
  exact dist_nonneg.trans (hw.id_le ⟨dist_nonneg,h⟩)

theorem Quiet.const (h : Quiet u r) (hx : ‖x‖ < r) :
    u =ᶠ[𝓝 x] fun _ => u 0 := by
  filter_upwards [(continuous_norm.continuousAt (x := x)).preimage_mem_nhds
    (Iio_mem_nhds hx)] with y hy
  exact h y hy

theorem zero_deriv (hu : Tiny σ u) : fderiv ℝ u 0 = 0 := by
  obtain ⟨a,ha,hq⟩ := hu.core
  rw [(hq.const (x := 0) (by simpa using ha)).fderiv_eq]
  simp

theorem hessian_norm (u : ℂ → ℝ) (x : ℂ) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ = ‖H2 u x‖ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ u)),
    norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]

theorem Tiny.deriv (hu : Tiny σ u) (x : ℂ) : ‖fderiv ℝ u x‖ ≤ ‖x‖/8 := by
  have hc : Differentiable ℝ (fderiv ℝ u) :=
    (hu.smooth.fderiv_right (m := 1) (by norm_cast)).differentiable le_rfl
  have hh := (convex_univ : Convex ℝ (univ : Set ℂ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hc z) (fun z _ => (hessian_norm u z).trans_le (hu.bounded z))
    (mem_univ 0) (mem_univ x)
  rw [zero_deriv hu,sub_zero,sub_zero] at hh
  linarith

theorem Tiny.value (hu : Tiny σ u) (x : ℂ) : |u x - u 0| ≤ ‖x‖^2/8 := by
  have hc : Differentiable ℝ u := hu.smooth.differentiable (by norm_cast)
  have hb (z : ℂ) (hz : z ∈ closedBall (0:ℂ) ‖x‖) : ‖fderiv ℝ u z‖ ≤ ‖x‖/8 := by
    rw [mem_closedBall,dist_zero_right] at hz
    exact (hu.deriv z).trans (by linarith)
  have hh := (convex_closedBall (0:ℂ) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hc z) hb (mem_closedBall_self (norm_nonneg _))
    (show x ∈ closedBall (0:ℂ) ‖x‖ by simp)
  rw [Real.norm_eq_abs,sub_zero] at hh
  linarith

theorem Tiny.center (hu : Tiny σ u) : |u 0| ≤ 1/8192 := by
  let x := ((1/32:ℝ) : ℂ)
  have hx : ‖x‖ = 1/32 := by norm_num [x]
  have hh := hu.value x
  rw [hu.outside x hx.ge,zero_sub,abs_neg,hx] at hh
  norm_num at hh
  exact hh

theorem glue {E : Type*} [NormedAddCommGroup E] {u v : ℂ → E}
    (hu : ∀ x y, dist x y ≤ 1 → ‖u x-u y‖ ≤ 2*σ (dist x y))
    (hu' : ∀ x y, dist x y ≤ 1 → u y = 0 → ‖u x‖ ≤ σ (dist x y))
    (hv : ∀ x y, dist x y ≤ 1 → ‖v x-v y‖ ≤ σ (dist x y))
    (hdis : ∀ z, u z = 0 ∨ v z = 0) (hd : dist x y ≤ 1) :
    ‖(u x+v x)-(u y+v y)‖ ≤ 2*σ (dist x y) ∧
      (u y+v y = 0 → ‖u x+v x‖ ≤ σ (dist x y)) := by
  have hv' (a b : ℂ) (h : dist a b ≤ 1) (hz : v b = 0) : ‖v a‖ ≤ σ (dist a b) := by
    simpa only [hz,sub_zero] using hv a b h
  have hd' : dist y x ≤ 1 := (dist_comm y x).trans_le hd
  constructor
  · rcases hdis x with hx|hx <;> rcases hdis y with hy|hy
    · rw [hx,hy,zero_add,zero_add]
      linarith [hv x y hd,norm_nonneg (v x-v y)]
    · rw [hx,hy,zero_add,add_zero,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hv' x y hd hy)
        ((hu' y x hd' hx).trans_eq (congrArg σ (dist_comm _ _))))
    · rw [hx,hy,add_zero,zero_add,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hu' x y hd hy)
        ((hv' y x hd' hx).trans_eq (congrArg σ (dist_comm _ _))))
    rw [hx,hy,add_zero,add_zero]
    exact hu x y hd
  intro he
  have hh : u y = 0 ∧ v y = 0 := by
    rcases hdis y with h|h
    · exact ⟨h,by simpa [h] using he⟩
    exact ⟨by simpa [h] using he,h⟩
  rcases hdis x with h|h
  · rw [h,zero_add]; exact hv' x y hd hh.2
  rw [h,add_zero]
  exact hu' x y hd hh.1

theorem Quiet.plus (hr : 0 < r) (hq : Quiet u (2*r)) (d : ℝ) :
    Quiet (u + bump r d) (r/2) := by
  intro z hz
  rw [Pi.add_apply,Pi.add_apply,hq z (by linarith),bump_small hr hz.le,
    bump_small hr (by rw [norm_zero]; positivity)]

theorem Tiny.add (hu : Tiny σ u) (hw : Modulus σ) (hC : CapCost C)
    (hr : 0 < r) (hr' : r ≤ 1/32) (hq : Quiet u (2*r))
    (hd : 16* |d| *C ≤ r^2*σ r) : Tiny σ (u + bump r d) := by
  have hr1 : r ≤ 1 := by linarith
  have he (z : ℂ) : H2 (u+bump r d) z = H2 u z + H2 (bump r d) z :=
    iteratedFDeriv_add_apply (hu.smooth.contDiffAt.of_le (by norm_cast))
      ((bump_smooth r d).contDiffAt.of_le (by norm_cast))
  have hdj (z : ℂ) : H2 u z = 0 ∨ H2 (bump r d) z = 0 := by
    rcases lt_or_ge r ‖z‖ with h|h
    · exact Or.inr (bump_jet_zero hr h d)
    exact Or.inl (jet_locally_const (hq.const (by linarith)) _ (by norm_num))
  have hg (x y : ℂ) (h : dist x y ≤ 1) :=
    glue hu.mod hu.half (bump_modulus hw hC hr hr1 hd) hdj h
  refine ⟨hu.smooth.add (bump_smooth r d),?_,?_,?_,?_,r/2,by positivity,hq.plus hr d⟩
  · intro z hz
    rw [Pi.add_apply,hu.outside z hz,bump_large hr (hr'.trans hz),add_zero]
  · intro z
    rw [he]
    rcases hdj z with h|h
    · rw [h,zero_add]
      have hh := hw.mono ⟨hr.le,hr1⟩ (right_mem_Icc.mpr zero_le_one) hr1
      linarith [hessian hC hr hd z,hw.one]
    rw [h,add_zero]
    exact hu.bounded _
  · intro x y h
    rw [he,he]
    exact (hg x y h).1
  intro x y h
  rw [he,he]
  exact (hg x y h).2

end Hills
end Water
