import MountainPasses.Ridge.Saddle.Critical

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {w : ℝ → ℝ} {f : E → F} {g : F → G} {x : E}

/-- Local C¹ regularity together with one modulus bound for all pairs in
a neighbourhood. The same notion on a product controls parameter families. -/
structure Controlled (w : ℝ → ℝ) (f : E → F) (x : E) : Prop where
  c1 : ContDiffAt ℝ 1 f x
  bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ y : E × E in 𝓝 (x,x),
    ‖fderiv ℝ f y.1 - fderiv ℝ f y.2‖ ≤ K * capped w (dist y.1 y.2)

namespace Controlled

theorem dc (h : Controlled w f x) : ContinuousAt (fderiv ℝ f) x :=
  (h.c1.fderiv_right (m := 0) (by simp)).continuousAt

theorem d (h : Controlled w f x) : DifferentiableAt ℝ f x := h.c1.differentiableAt le_rfl

theorem ev (h : Controlled w f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (h.c1.eventually (by simp)).mono fun _ hh => hh.differentiableAt le_rfl

theorem congr {u : E → F} (h : Controlled w f x) (he : u =ᶠ[𝓝 x] f) : Controlled w u x := by
  obtain ⟨K,hK,hb⟩ := h.bound
  refine ⟨h.c1.congr_of_eventuallyEq he,K,hK,?_⟩
  filter_upwards [hb,(he.fderiv (𝕜 := ℝ)).prod_nhds (he.fderiv (𝕜 := ℝ))] with z hz h'
  rwa [h'.1,h'.2]

theorem smooth (hw : Modulus w) (h : ContDiffAt ℝ ∞ f x) : Controlled w f x := by
  obtain ⟨K,U,hU,hk⟩ := ((Jet.dsm h).of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))).exists_lipschitzOnWith
  have hc : ∀ᶠ y : E × E in 𝓝 (x,x), dist y.1 y.2 < 1 :=
    (continuousAt_fst.dist continuousAt_snd).eventually
      (gt_mem_nhds (show dist x x < 1 by simp))
  refine ⟨h.of_le (by simp),max 1 K,le_max_left _ _,?_⟩
  filter_upwards [hc,(eventually_mem_set.mpr hU).prod_nhds (eventually_mem_set.mpr hU)] with z hz h'
  rw [← dist_eq_norm,cap_eq ⟨dist_nonneg,hz.le⟩]
  exact (hk.dist_le_mul _ h'.1 _ h'.2).trans (mul_le_mul (le_max_right _ _)
    (hw.id_le ⟨dist_nonneg,hz.le⟩) dist_nonneg (by positivity))

theorem clm_est (l m : F →L[ℝ] G) (A B : E →L[ℝ] F) :
    ‖l.comp A - m.comp B‖ ≤ ‖l‖ * ‖A-B‖ + ‖l-m‖ * ‖B‖ := by
  rw [show l.comp A - m.comp B = l.comp (A-B) + (l-m).comp B by
    rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]; abel]
  exact (norm_add_le _ _).trans (add_le_add (l.opNorm_comp_le _) ((l-m).opNorm_comp_le _))

theorem bounded (h : Controlled w f x) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y‖ ≤ M := by
  refine ⟨‖fderiv ℝ f x‖+1,by linarith [norm_nonneg (fderiv ℝ f x)],?_⟩
  exact (h.dc.norm.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ h => le_of_lt h)

theorem comp (hw : Modulus w) (hg : Controlled w g (f x)) (h : Controlled w f x) :
    Controlled w (g ∘ f) x := by
  obtain ⟨A,hA,ha⟩ := h.bound
  obtain ⟨B,hB,hb⟩ := hg.bound
  obtain ⟨C,hC,hc⟩ := h.bounded
  obtain ⟨D,hD,hd⟩ := hg.bounded
  obtain ⟨K,U,hU,hk⟩ := h.c1.exists_lipschitzOnWith
  let L : ℝ := max 1 K
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : 0 ≤ L := zero_le_one.trans hL
  have hA' := zero_le_one.trans hA
  have hB' := zero_le_one.trans hB
  have hC' := zero_le_one.trans hC
  have hD' := zero_le_one.trans hD
  have hcf := h.c1.continuousAt
  have hff : ContinuousAt (fun z : E × E => (f z.1,f z.2)) (x,x) :=
    (hcf.comp continuousAt_fst).prodMk (hcf.comp continuousAt_snd)
  have hev : ∀ᶠ z in 𝓝 x, fderiv ℝ (g ∘ f) z = (fderiv ℝ g (f z)).comp (fderiv ℝ f z) := by
    filter_upwards [h.ev,hcf.eventually hg.ev] with z hz ht
    exact fderiv_comp z ht hz
  have hu := eventually_mem_set.mpr hU
  refine ⟨hg.c1.comp x h.c1,D*A+(B*L)*C,
    (one_le_mul_of_one_le_of_one_le hD hA).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  filter_upwards [ha,hff.eventually hb,hev.prod_nhds hev,(hcf.eventually hd).prod_nhds hc,
    hu.prod_nhds hu] with z hz ht he hv hu'
  have hm := cap_scale hw dist_nonneg hL ((hk.dist_le_mul z.1 hu'.1 z.2 hu'.2).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
  rw [he.1,he.2]
  refine (clm_est _ _ _ _).trans ?_
  have hh := ht.trans (mul_le_mul_of_nonneg_left hm hB')
  exact (add_le_add (mul_le_mul hv.1 hz (norm_nonneg _) hD')
      (mul_le_mul hh hv.2 (norm_nonneg _) (by have := cap_nn hw (dist_nonneg (x := z.1) (y := z.2)); positivity))).trans_eq
    (by ring)

theorem prodMk {u : E → G} (h : Controlled w f x) (hu : Controlled w u x) :
    Controlled w (fun y => (f y,u y)) x := by
  obtain ⟨A,hA,ha⟩ := h.bound
  obtain ⟨B,hB,hb⟩ := hu.bound
  refine ⟨h.c1.prodMk hu.c1,A+B,by linarith,?_⟩
  have hev := h.ev.and hu.ev
  filter_upwards [ha,hb,hev.prod_nhds hev] with z hz ht he
  have hp : 0 ≤ capped w (dist z.1 z.2) :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hz) (zero_lt_one.trans_le hA)
  rw [add_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans
    (hz.trans (le_add_of_nonneg_right (by have := zero_le_one.trans hB; positivity))))
  intro v
  rw [(he.1.1.hasFDerivAt.prodMk he.1.2.hasFDerivAt).fderiv,
    (he.2.1.hasFDerivAt.prodMk he.2.2.hasFDerivAt).fderiv]
  have h1 := ContinuousLinearMap.le_of_opNorm_le _ hz v
  have h2 := ContinuousLinearMap.le_of_opNorm_le _ ht v
  rw [add_mul]
  exact max_le (h1.trans (le_add_of_nonneg_right ((norm_nonneg _).trans h2)))
    (h2.trans (le_add_of_nonneg_left ((norm_nonneg _).trans h1)))

end Controlled
end MountainPasses.Ridge
