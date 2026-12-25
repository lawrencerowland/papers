import MountainPasses.Ridge.Area.Integrating
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace MountainPasses.Ridge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A scalar equation with a nonsingular last derivative. The other
coordinates may include the prescribed merge heights. -/
theorem solve_local {f : E × ℝ → ℝ} {p : E} {x d : ℝ}
    (hf : ContDiffAt ℝ ∞ f (p,x))
    (hf' : HasDerivAt (fun t => f (p,t)) d x) (hd : d ≠ 0) :
    ∃ g : E × ℝ → ℝ, g (p,f (p,x)) = x ∧ ContDiffAt ℝ ∞ g (p,f (p,x)) ∧
      (∀ᶠ q in 𝓝 (p,f (p,x)), f (q.1,g q) = q.2) ∧
      (∀ᶠ q in 𝓝 (p,x), g (q.1,f q) = q.2) := by
  letI := FiniteDimensional.complete ℝ E
  let H : E × ℝ → E × ℝ := fun z => (z.1,f z)
  let A := fderiv ℝ f (p,x)
  let L := (ContinuousLinearMap.fst ℝ E ℝ).prod A
  have hA : HasFDerivAt f A (p,x) := (hf.differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt H L (p,x) := hasFDerivAt_fst.prodMk hA
  have vert (u : ℝ) : A (0,u) = u * d := by
    have h := (hA.comp x (hasFDerivAt_prodMk_right p x)).unique hf'.hasFDerivAt
    simpa using DFunLike.congr_fun h u
  have hk : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨q,y⟩ h
    have hq : q = 0 := congrArg Prod.fst h
    subst q
    have hy : A (0,y) = 0 := congrArg Prod.snd h
    rw [vert] at hy
    rw [(mul_eq_zero.mp hy).resolve_right hd]
    rfl
  let e := ContinuousLinearEquiv.ofBijective L hk (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)))
  have he : HasFDerivAt H (e : E × ℝ →L[ℝ] E × ℝ) (p,x) := hL
  have hs : ContDiffAt ℝ ∞ H (p,x) := contDiffAt_fst.prodMk hf
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let B := hs.toOpenPartialHomeomorph H he hn
  have hB : (p,x) ∈ B.source := hs.mem_toOpenPartialHomeomorph_source he hn
  have hC : ContDiffAt ℝ ∞ B.symm (H (p,x)) := hs.to_localInverse he hn
  refine ⟨fun z => (B.symm z).2, congrArg Prod.snd (B.left_inv hB), hC.snd, ?_, ?_⟩
  · filter_upwards [B.open_target.mem_nhds (B.map_source hB)] with z hz
    have h : H (B.symm z) = z := B.right_inv hz
    have hx' := congrArg Prod.fst h
    change (B.symm z).1 = z.1 at hx'
    rw [← hx']
    exact congrArg Prod.snd h
  · filter_upwards [B.open_source.mem_nhds hB] with z hz
    exact congrArg Prod.snd (B.left_inv hz)

theorem solve_smooth {f g : E × ℝ → ℝ} {p : E} {x d : ℝ}
    (hf : ContDiffAt ℝ ∞ f (p,x))
    (hf' : HasDerivAt (fun t => f (p,t)) d x) (hd : d ≠ 0)
    (hinv : ∀ᶠ q in 𝓝 (p,x), g (q.1,f q) = q.2) :
    ContDiffAt ℝ ∞ g (p,f (p,x)) := by
  obtain ⟨u,hu,hs,hv,_⟩ := solve_local hf hf' hd
  have ht : Tendsto (fun q : E × ℝ => (q.1,u q)) (𝓝 (p,f (p,x))) (𝓝 (p,x)) := by
    simpa [hu] using (continuousAt_fst.prodMk_nhds hs.continuousAt)
  apply hs.congr_of_eventuallyEq
  filter_upwards [ht.eventually hinv,hv] with q h he
  change g (q.1,f (q.1,u q)) = u q at h
  rwa [he, Prod.mk.eta] at h

end MountainPasses.Ridge
