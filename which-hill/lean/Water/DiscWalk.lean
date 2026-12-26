import Water.Budget
import Paired.PassLaw

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
namespace Water.Down
open MountainPasses

open TwoSummits

/-! The closed disc and the original passHeight. The rim can have
nonpositive heights. The interior need only be positive along some crossing. -/

variable {f : ℂ → ℝ} {σ : ℝ → ℝ} {P Q : ℂ} {d L : ℝ}

theorem disc_control (hf : Regular σ f) (hs : Modulus σ)
    (hr : ∀ z ∈ sphere (0:ℂ) 1, f z ≤ 0) : Controlled inside f σ := by
  refine ⟨⟨inside_open,convex_ball _ _,hf.c1⟩,fun _ ha =>
    core_compact disc_compact inside_subset hf.cont ?_ ha,?_⟩
  · intro z hz hn
    exact hr z (mem_sphere.mpr ((mem_closedBall.mp hz).antisymm
      (le_of_not_gt (fun h => hn (mem_ball.mpr h)))))
  obtain ⟨M,hM⟩ := hf.grad
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro x hx y hy hxy
  have he := hM x hx y hy hxy
  rw [gradient,gradient,← map_sub,LinearIsometryEquiv.norm_map] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (dist_nonneg.trans (hs.id_le ⟨dist_nonneg,hxy⟩)))

theorem disc_lower (hf : ContinuousOn f disc) (hw : d ∈ bills disc f P Q) :
    f P-passHeight f P Q ≤ d := by
  obtain ⟨γ,hγ,hi,h₀,h₁,hd⟩ := hw
  have hc : Continuous Paired.clockSquare := by unfold Paired.clockSquare;fun_prop
  let τ : Path P Q := ⟨⟨γ ∘ Paired.clockSquare,hγ.comp_continuous hc Paired.clock_mem⟩,
    by simp [Paired.clockSquare,h₀],by norm_num [Paired.clockSquare,h₁]⟩
  have ht : range τ ⊆ disc := range_subset_iff.mpr fun t => hi (Paired.clock_mem t)
  obtain ⟨m,hm⟩ := ((isCompact_range τ.continuous).image_of_continuousOn
    (hf.mono ht)).exists_isLeast ((range_nonempty τ).image f)
  have hu : m ≤ passHeight f P Q := le_csSup (minima_bdd f P Q) ⟨τ,ht,hm⟩
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := hm.1
  apply (sub_le_sub_left hu _).trans
  simpa only [Function.comp_apply,h₀] using includes_drop hd (Paired.clock_mem t)

theorem disc_upper (hf : Regular σ f) (hs : Modulus σ) (hd : osgood σ = ⊤)
    (hr : ∀ z ∈ sphere (0:ℂ) 1, f z ≤ 0)
    (hl : ∀ z ∈ inside, IsLocalMax f z → z = P ∨ z = Q)
    (hp : P ∈ inside) (hq : Q ∈ inside) (h0 : 0 < passHeight f P Q)
    (he : f P-passHeight f P Q < L) :
    ∃ d < L, Nonempty (Trail inside f P Q d) := by
  obtain ⟨a,⟨γ,hγ,hm⟩,ha⟩ := exists_lt_of_lt_csSup
    (minima_nonempty hf.cont (inside_subset hp) (inside_subset hq))
    (show max 0 (f P-L) < passHeight f P Q from max_lt h0 (by linarith))
  have hhi := lt_of_le_of_lt (le_max_left _ _) ha
  have hh : ∀ z ∈ range γ, a ≤ f z := fun _ hz => hm.2 (mem_image_of_mem f hz)
  have hi : range γ ⊆ inside := by
    intro z hz
    by_contra hn
    have hZ := mem_sphere.mpr ((mem_closedBall.mp (hγ hz)).antisymm
      (le_of_not_gt (fun h => hn (mem_ball.mpr h))))
    exact (hhi.trans_le ((hh z hz).trans (hr z hZ))).false
  exact escape (disc_control hf hs hr) hs hd hl (isPreconnected_range γ.continuous)
    ⟨0,γ.source⟩ ⟨1,γ.target⟩ hi hhi hh (by linarith [le_max_right 0 (f P-L)])

theorem disc_descent (hf : Regular σ f) (hs : Modulus σ) (hd : osgood σ = ⊤)
    (hr : ∀ z ∈ sphere (0:ℂ) 1, f z ≤ 0)
    (hl : ∀ z ∈ inside, IsLocalMax f z → z = P ∨ z = Q)
    (hp : P ∈ inside) (hq : Q ∈ inside) (h0 : 0 < passHeight f P Q) :
    sInf (bills disc f P Q) = f P-passHeight f P Q := by
  refine cut (fun _ h => disc_lower hf.cont h) ?_
  intro L hL
  obtain ⟨d,he,⟨T⟩⟩ := disc_upper hf hs hd hr hl hp hq h0 hL
  exact ⟨d,he,T.bill inside_subset⟩

end Water.Down
