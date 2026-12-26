import Detours.Expense

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

variable {a b B d : ℝ} {f : Plane → ℝ}

/-- A change of clock may collapse constant pieces. It preserves the budget. -/
theorem retime_image {γ : ℝ → Plane} {v : ℝ → ℝ} (h : a ≤ b)
    (hi : ∀ t ∈ Icc a b, γ t ∈ yard) (hc : ContinuousOn v (Icc a b))
    (hd : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → span (γ s) (γ t) ≤ v t-v s)
    (hcst : Account (f ∘ γ) a b B) :
    ∃ T : Trip yard (γ a) (γ b) (v b-v a),
      Account (f ∘ T.go) 0 (v b-v a) B ∧ ∀ t, T.go t ∈ γ '' Icc a b := by
  have ha := left_mem_Icc.mpr h
  have hb := right_mem_Icc.mpr h
  have hn : 0 ≤ v b-v a := (span_nn _ _).trans (hd a ha b hb h)
  let u : ℝ → ℝ := fun t => projIcc 0 (v b-v a) hn t
  have hu (t : ℝ) : u t+v a ∈ Icc (v a) (v b) := by
    have hh : u t ∈ Icc (0:ℝ) (v b-v a) := (projIcc _ _ hn t).property
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have he (t : ℝ) : ∃ s ∈ Icc a b, v s = u t+v a := intermediate_value_Icc h hc (hu t)
  choose w hw hv using he
  have hm : MonotoneOn w (Icc 0 (v b-v a)) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with h|h
    · exact h ▸ le_rfl
    by_contra! hg
    have hz := (span_nn _ _).trans (hd _ (hw t) _ (hw s) hg.le)
    rw [hv,hv,show u s = s by simp [u,projIcc,hs.1,hs.2],
      show u t = t by simp [u,projIcc,ht.1,ht.2]] at hz
    linarith
  refine ⟨⟨γ ∘ w,hn,?_,?_,fun t => hi _ (hw t),?_⟩,
    hcst.pull hn (fun t _ => hw t) hm,fun t => ⟨w t,hw t,rfl⟩⟩
  · have hx := hd a ha _ (hw 0) (hw 0).1
    rw [hv,show u 0 = 0 by simp [u,projIcc,hn],zero_add,sub_self] at hx
    exact (span_zero.mp (hx.antisymm (span_nn _ _))).symm
  · have hx := hd _ (hw _) b hb (hw (v b-v a)).2
    rw [hv,show u (v b-v a) = v b-v a by simp [u,projIcc,hn],sub_add_cancel,sub_self] at hx
    exact span_zero.mp (hx.antisymm (span_nn _ _))
  intro s t hst
  have hl : |u t-u s| ≤ t-s := by
    have ht := (LipschitzWith.projIcc hn).dist_le_mul t s
    rw [Subtype.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),
      NNReal.coe_one,one_mul] at ht
    exact ht
  simp only [Function.comp_apply]
  rcases le_total (w s) (w t) with hi|hi
  · have he := hd _ (hw s) _ (hw t) hi
    rw [hv,hv,add_sub_add_right_eq_sub] at he
    exact he.trans ((le_abs_self _).trans hl)
  rw [span_symm]
  have he := hd _ (hw t) _ (hw s) hi
  rw [hv,hv,add_sub_add_right_eq_sub] at he
  rw [abs_sub_comm] at hl
  exact he.trans ((le_abs_self _).trans hl)

theorem retime {γ : ℝ → Plane} {v : ℝ → ℝ} (h : a ≤ b)
    (hi : ∀ t ∈ Icc a b, γ t ∈ yard) (hc : ContinuousOn v (Icc a b))
    (hd : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → span (γ s) (γ t) ≤ v t-v s)
    (hcst : Account (f ∘ γ) a b B) :
    Can f (γ a) (γ b) (v b-v a) B := by
  obtain ⟨T,hT,_⟩ := retime_image h hi hc hd hcst
  exact ⟨T,hT⟩

theorem variation_bound (T : Trip yard P Q d) (hT : Account (f ∘ T.go) 0 d B)
    (h : Shortest f d B) :
    ENNReal.ofReal d ≤ eVariationOn T.X (Icc 0 d) + eVariationOn T.swap.X (Icc 0 d) := by
  let v := fun s => elapsed T.X s + elapsed T.swap.X s
  have hc : Continuous v := (paid_cont T.X_lip).add (paid_cont T.swap.X_lip)
  have hm := retime T.nonneg (γ := T.go) (fun t _ => T.inside t) hc.continuousOn (by
    intro s _ t _ hs
    change |T.X s-T.X t|+|T.swap.X s-T.swap.X t| ≤ v t-v s
    unfold v
    linarith [(paid T.X_lip hs).1,(paid T.swap.X_lip hs).1]) hT
  rw [T.start,T.stop] at hm
  have hn := h _ hm
  have h₁ := (T.X_lip.locallyBoundedVariationOn univ) 0 d (mem_univ _) (mem_univ _)
  have h₂ := (T.swap.X_lip.locallyBoundedVariationOn univ) 0 d (mem_univ _) (mem_univ _)
  simp only [univ_inter] at h₁ h₂
  simp only [v,elapsed,variationOnFromTo.self,variationOnFromTo.eq_of_le _ _ T.nonneg,
    univ_inter,add_zero,sub_zero] at hn
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩),
    ENNReal.toReal_add h₁ h₂]
  exact hn


theorem possible (hf : Admissible f) (hB : 800-bestPass f < B) :
    ∃ d, Can f P Q d B := by
  obtain ⟨c,hc,X,Y,hw,hb,⟨k,hk⟩,_⟩ := Down.almost hf hB
  let γ := fun t => (X t,Y t)
  have hi (t) (ht : t ∈ times) : γ t ∈ yard := ⟨walk_in hw ht,le_rfl⟩
  have he := retime (by norm_num : (-1:ℝ) ≤ 1) hi
    (show ContinuousOn (fun t : ℝ => 2*k*t) times by fun_prop) (by
      intro x hx y hy h
      have hh := hk.dist_le_mul x hx y hy
      rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hh
      exact (span_le _ _).trans (show 2*dist (γ x) (γ y) ≤ _ by unfold γ;linarith))
    (f := f) ((account_iff.mpr hb).bigger hc.le)
  rw [show γ (-1) = P by simp [γ,P,hw.2.2.1,hw.2.2.2.1],
    show γ 1 = Q by simp [γ,Q,hw.2.2.2.2.1,hw.2.2.2.2.2.1]] at he
  exact ⟨_,he⟩

end Descent
end Detours
