import MountainPasses.Ridge.Model.Control

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {w : ℝ → ℝ} {f : E → F} {g : F → G} {x : E}

theorem cap_pos (hw : Modulus w) {r : ℝ} (hr : 0 < r) : 0 < capped w r :=
  hw.pos (lt_min (lt_max_of_lt_left hr) zero_lt_one) (clip_mem r).2

namespace Controlled

theorem compact (hw : Modulus w) {s : Set E} (hs : IsCompact s)
    (h : ∀ x ∈ s, Controlled w f x) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 1 →
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K*w (dist x y) := by
  let a := fun z : E × E => ‖fderiv ℝ f z.1 - fderiv ℝ f z.2‖
  let b := fun z : E × E => capped w (dist z.1 z.2)
  let U := fun r : ℝ => interior {z | a z ≤ r*b z}
  have hm : Monotone U := by
    intro l r hl
    apply interior_mono
    intro z hz
    exact le_trans hz (mul_le_mul_of_nonneg_right hl (cap_nn hw dist_nonneg))
  have hc : s ×ˢ s ⊆ ⋃ r : ℝ, U r := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases he : x = y
    · subst y
      obtain ⟨K,_,hK⟩ := (h x hx).bound
      exact mem_iUnion.mpr ⟨K,mem_interior_iff_mem_nhds.mpr hK⟩
    have ha : ContinuousAt a (x,y) :=
      (((h x hx).dc.comp continuousAt_fst).sub ((h y hy).dc.comp continuousAt_snd)).norm
    have hb : ContinuousAt b (x,y) := (cap_cont hw).continuousAt.comp
      (continuousAt_fst.dist continuousAt_snd)
    have hp : 0 < b (x,y) := cap_pos hw (dist_pos.mpr he)
    let M := a (x,y)/b (x,y)+1
    have ht : a (x,y) < M*b (x,y) := by unfold M;rw [add_mul,div_mul_cancel₀ _ hp.ne'];linarith
    refine mem_iUnion.mpr ⟨M,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (ha.eventually_lt (continuousAt_const.mul hb) ht).mono fun _ hz => hz.le
  obtain ⟨K,hK⟩ := (hs.prod hs).elim_directed_cover U (fun _ => isOpen_interior) hc hm.directed_le
  refine ⟨max 1 K,le_max_left _ _,fun x hx y hy hxy => ?_⟩
  rw [← cap_eq (w := w) ⟨dist_nonneg,hxy⟩]
  exact interior_subset (s := {z | a z ≤ max 1 K * b z}) (a := (x,y)) (hm (le_max_right 1 K) (hK (show (x,y) ∈ s ×ˢ s from ⟨hx,hy⟩)))

theorem slice_d {u : E → ℂ → ℝ} {p : E} {z : ℂ}
    (h : Controlled w (Function.uncurry u) (p,z)) :
    fderiv ℝ (u p) z =
      (fderiv ℝ (Function.uncurry u) (p,z)).comp (ContinuousLinearMap.inr ℝ E ℂ) :=
  (h.d.hasFDerivAt.comp (g := Function.uncurry u) z (hasFDerivAt_prodMk_right p z)).fderiv

theorem slice_norm {u : E → ℂ → ℝ} {p q : E} {x y : ℂ}
    (h : Controlled w (Function.uncurry u) (p,x)) (k : Controlled w (Function.uncurry u) (q,y)) :
    ‖fderiv ℝ (u p) x - fderiv ℝ (u q) y‖ ≤
    ‖fderiv ℝ (Function.uncurry u) (p,x) - fderiv ℝ (Function.uncurry u) (q,y)‖ := by
  rw [h.slice_d,k.slice_d,← ContinuousLinearMap.sub_comp]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [ContinuousLinearMap.comp_apply]
  simpa [Prod.norm_def] using
    (fderiv ℝ (Function.uncurry u) (p,x) - fderiv ℝ (Function.uncurry u) (q,y)).le_opNorm
      (ContinuousLinearMap.inr ℝ E ℂ v)

end Controlled

open scoped Gradient

theorem grad_norm {u v : ℂ → ℝ} {z y : ℂ} :
    ‖∇ u z - ∇ v y‖ = ‖fderiv ℝ u z - fderiv ℝ v y‖ := by
  rw [gradient,gradient,← map_sub,LinearIsometryEquiv.norm_map]

/-- The norm used here controls values and gradients uniformly on the
closed disc. The bound on the modulus may depend on the neighbourhood. -/
structure Varies (w : ℝ → ℝ) (P : Set E) (u : E → ℂ → ℝ) : Prop where
  continuous : ∀ p ∈ P, ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝[P] p, ∀ z ∈ disc,
    |u q z-u p z| < ε ∧ ‖∇ (u q) z - ∇ (u p) z‖ < ε
  modulus : ∀ p ∈ P, ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ q in 𝓝[P] p, ∀ x ∈ disc, ∀ y ∈ disc, dist x y ≤ 1 →
    ‖∇ (u q) x - ∇ (u q) y‖ ≤ K*w (dist x y)

theorem Controlled.varies [ProperSpace E] {u : E → ℂ → ℝ} {P : Set E} (hw : Modulus w)
    (hP : IsOpen P) (h : ∀ p ∈ P, ∀ z ∈ disc, Controlled w (Function.uncurry u) (p,z)) :
    Varies w P u := by
  constructor
  · intro p hp ε hε
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hP.mem_nhds hp)
    let a := Function.uncurry u
    let k := closedBall p r ×ˢ disc
    have hk := (isCompact_closedBall p r).prod disc_compact
    have hC : ContinuousOn (fun z => (a z,fderiv ℝ a z)) k := by
      intro z hz
      have hh := h z.1 (hsub hz.1) z.2 hz.2
      exact (hh.c1.continuousAt.prodMk hh.dc).continuousWithinAt
    obtain ⟨d,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp
      (hk.uniformContinuousOn_of_continuous hC) ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds p hr),
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hd)] with q hq hq'
    intro z hz
    have he := hh (q,z) ⟨hq,hz⟩ (p,z) ⟨mem_closedBall_self hr.le,hz⟩
      (by simpa [Prod.dist_eq] using mem_ball.mp hq')
    rw [Prod.dist_eq,max_lt_iff] at he
    rw [grad_norm]
    exact ⟨by simpa [Real.dist_eq,a] using he.1,
      (Controlled.slice_norm (h q (hsub hq) z hz) (h p hp z hz)).trans_lt
        (by simpa only [dist_eq_norm] using he.2)⟩
  intro p hp
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hP.mem_nhds hp)
  obtain ⟨K,hK,he⟩ := Controlled.compact hw ((isCompact_closedBall p r).prod disc_compact)
    (f := Function.uncurry u) (fun z hz => h _ (hsub hz.1) _ hz.2)
  refine ⟨K,hK,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds p hr)] with q hq
  intro x hx y hy hxy
  rw [grad_norm]
  refine (Controlled.slice_norm (h q (hsub hq) x hx) (h q (hsub hq) y hy)).trans ?_
  simpa [Prod.dist_eq] using he (q,x) ⟨hq,hx⟩ (q,y) ⟨hq,hy⟩ (by simpa [Prod.dist_eq] using hxy)

theorem Sector.terrain_controlled (hw : Modulus w) (hf : osgood w ≠ ⊤) (c : ℝ) (z : ℂ) :
    Controlled w (terrain (U w) c) z := by
  by_cases hz : z = 0
  · subst z
    have h : Controlled w (S (U w)) 0 := by
      obtain ⟨K,hK,hh⟩ := S_modulus hw hf
      exact ⟨(S_C1 hw hf).contDiffAt,K,hK,Eventually.of_forall fun p => hh p.1 p.2⟩
    exact (Controlled.comp hw (g := fun t => c*t) (Controlled.smooth hw (by fun_prop)) h).congr
      (terrain_near _ _)
  exact Controlled.smooth hw (terrain_sm (U_finite hw hf) c hz)

end MountainPasses.Ridge
