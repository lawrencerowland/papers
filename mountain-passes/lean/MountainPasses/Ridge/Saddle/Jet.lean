import MountainPasses.Ridge.Saddle.Gauge

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A common bound on the value and the two derivatives at a base point. -/
structure Jet (u : E → F) (x : E) (C : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ u x
  val : ‖u x‖ ≤ C
  first : ∀ v, ‖fderiv ℝ u x v‖ ≤ C * ‖v‖
  second : ∀ v w, ‖fderiv ℝ (fderiv ℝ u) x v w‖ ≤ C * ‖v‖ * ‖w‖

namespace Jet
variable {u : E → F} {g : F → G} {x : E} {C L : ℝ}

theorem ev (h : ContDiffAt ℝ ∞ u x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
  ((h.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp)).mono
    fun _ hh => hh.differentiableAt le_rfl

theorem dsm (h : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (fderiv ℝ u) x :=
  h.fderiv_right (by simp)

theorem d (h : ContDiffAt ℝ ∞ u x) : DifferentiableAt ℝ u x :=
  h.differentiableAt (by simp)

theorem chain (hg : ContDiffAt ℝ ∞ g (u x)) (hu : ContDiffAt ℝ ∞ u x) (v : E) :
    fderiv ℝ (g ∘ u) x v = fderiv ℝ g (u x) (fderiv ℝ u x v) := by
  rw [fderiv_comp x (d hg) (d hu)]
  rfl

theorem chain₂ (hg : ContDiffAt ℝ ∞ g (u x)) (hu : ContDiffAt ℝ ∞ u x) (v w : E) :
    fderiv ℝ (fderiv ℝ (g ∘ u)) x v w =
      fderiv ℝ g (u x) (fderiv ℝ (fderiv ℝ u) x v w) +
      fderiv ℝ (fderiv ℝ g) (u x) (fderiv ℝ u x v) (fderiv ℝ u x w) := by
  have he : fderiv ℝ (g ∘ u) =ᶠ[𝓝 x]
      fun z => ((fderiv ℝ g ∘ u) z).comp (fderiv ℝ u z) := by
    filter_upwards [ev hu,hu.continuousAt.eventually (ev hg)] with z hz ht
    exact fderiv_comp z ht hz
  have hc := ((d (dsm hg)).hasFDerivAt.comp x (d hu).hasFDerivAt).clm_comp
    (d (dsm hu)).hasFDerivAt
  rw [he.fderiv_eq, hc.fderiv]
  rfl

theorem linear (l : F →L[ℝ] G) (y : F) :
    fderiv ℝ (fderiv ℝ l) y = 0 := by
  have he : fderiv ℝ (⇑l) = Function.const F l := funext fun _ => l.hasFDerivAt.fderiv
  rw [he, fderiv_const]
  rfl

theorem aff₂ (l : F →L[ℝ] G) (hu : ContDiffAt ℝ ∞ u x) (v w : E) :
    fderiv ℝ (fderiv ℝ (l ∘ u)) x v w = l (fderiv ℝ (fderiv ℝ u) x v w) := by
  rw [chain₂ l.contDiff.contDiffAt hu,linear,l.hasFDerivAt.fderiv]
  simp

theorem prod (hu : ContDiffAt ℝ ∞ u x) {k : E → G} (hk : ContDiffAt ℝ ∞ k x)
    (v : E) : fderiv ℝ (fun z => (u z,k z)) x v = (fderiv ℝ u x v,fderiv ℝ k x v) := by
  rw [((d hu).hasFDerivAt.prodMk (d hk).hasFDerivAt).fderiv]
  rfl

theorem prod₂ (hu : ContDiffAt ℝ ∞ u x) {k : E → G} (hk : ContDiffAt ℝ ∞ k x)
    (v w : E) : fderiv ℝ (fderiv ℝ (fun z => (u z,k z))) x v w =
      (fderiv ℝ (fderiv ℝ u) x v w,fderiv ℝ (fderiv ℝ k) x v w) :=
  Prod.ext (aff₂ (ContinuousLinearMap.fst ℝ F G) (hu.prodMk hk) v w).symm
    (aff₂ (ContinuousLinearMap.snd ℝ F G) (hu.prodMk hk) v w).symm

theorem compact {s : Set E} (hs : IsCompact s) (h : ∀ x ∈ s, ContDiffAt ℝ ∞ u x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ s, Jet u x C := by
  obtain ⟨a,ha⟩ := hs.exists_bound_of_continuousOn
    (show ContinuousOn u s from fun x hx => (h x hx).continuousAt.continuousWithinAt)
  obtain ⟨b,hb⟩ := hs.exists_bound_of_continuousOn (f := fderiv ℝ u) (show ContinuousOn (fderiv ℝ u) s from
    fun x hx => (dsm (h x hx)).continuousAt.continuousWithinAt)
  obtain ⟨c,hc⟩ := hs.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ u))
    (show ContinuousOn (fderiv ℝ (fderiv ℝ u)) s from
      fun x hx => (dsm (dsm (h x hx))).continuousAt.continuousWithinAt)
  refine ⟨max 1 (max a (max b c)), by grind, fun x hx =>
    ⟨h x hx,(ha x hx).trans (by grind),fun v => ContinuousLinearMap.le_of_opNorm_le _
      ((hb x hx).trans (by grind)) v,fun v w => ContinuousLinearMap.le_of_opNorm_le _ ?_ w⟩⟩
  exact ContinuousLinearMap.le_of_opNorm_le _ ((hc x hx).trans (by grind)) v

theorem nonneg (hu : Jet u x C) : 0 ≤ C := (norm_nonneg _).trans hu.val

theorem mono (hu : Jet u x C) (hc : C ≤ L) : Jet u x L :=
  ⟨hu.smooth,hu.val.trans hc,fun v => (hu.first v).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _)),fun v w => (hu.second v w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (norm_nonneg _))⟩

theorem congr {k : E → F} (hu : Jet u x C) (he : k =ᶠ[𝓝 x] u) : Jet k x C :=
  ⟨hu.smooth.congr_of_eventuallyEq he,by rw [he.eq_of_nhds]; exact hu.val,
    by rw [he.fderiv_eq]; exact hu.first,by rw [he.fderiv.fderiv_eq]; exact hu.second⟩

theorem prodMk {k : E → G} (hu : Jet u x C) (hk : Jet k x C) :
    Jet (fun z => (u z,k z)) x C := by
  refine ⟨hu.smooth.prodMk hk.smooth, max_le hu.val hk.val,?_,?_⟩
  · intro v
    rw [prod hu.smooth hk.smooth]
    exact max_le (hu.first v) (hk.first v)
  intro v w
  rw [prod₂ hu.smooth hk.smooth]
  exact max_le (hu.second v w) (hk.second v w)

theorem comp (hg : Jet g (u x) L) (hu : Jet u x C) :
    Jet (g ∘ u) x (L*(1+C+C^2)) := by
  have hc := hu.nonneg
  have hl := hg.nonneg
  refine ⟨hg.smooth.comp x hu.smooth,hg.val.trans ?_,?_,?_⟩
  · exact le_mul_of_one_le_right hl (by nlinarith)
  · intro v
    rw [chain hg.smooth hu.smooth]
    exact (hg.first _).trans ((mul_le_mul_of_nonneg_left (hu.first v) hl).trans
      (by rw [← mul_assoc]; gcongr; nlinarith))
  intro v w
  rw [chain₂ hg.smooth hu.smooth]
  calc
    _ ≤ L*(C*‖v‖*‖w‖) + L*(C*‖v‖)*(C*‖w‖) := by
      refine (norm_add_le _ _).trans (add_le_add ((hg.first _).trans ?_) ((hg.second _ _).trans ?_))
      · exact mul_le_mul_of_nonneg_left (hu.second v w) hl
      gcongr
      · exact hu.first v
      exact hu.first w
    _ = L*(C+C^2)*‖v‖*‖w‖ := by ring
    _ ≤ _ := by gcongr; linarith

end Jet
end MountainPasses.Ridge
