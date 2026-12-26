import Detours.ExpenseJoin

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

variable {B d s t x a b : ℝ} {p q : Plane} {f : Plane → ℝ} {g : ℝ → ℝ}

theorem no_turn (hg : Continuous g) (h : ∀ y ∈ spanOpen a b, deriv g y ≠ 0) :
    MonotoneOn g (uIcc a b) ∨ AntitoneOn g (uIcc a b) := by
  have hi : InjOn g (uIcc a b) := by
    intro u hu v hv he
    by_contra hn
    rcases lt_or_gt_of_ne hn with h'|h'
    · obtain ⟨z,hz,h0⟩ := exists_deriv_eq_zero h' hg.continuousOn he
      exact h z ⟨hu.1.trans_lt hz.1,hz.2.trans_le hv.2⟩ h0
    obtain ⟨z,hz,h0⟩ := exists_deriv_eq_zero h' hg.continuousOn he.symm
    exact h z ⟨hv.1.trans_lt hz.1,hz.2.trans_le hu.2⟩ h0
  exact (hg.continuousOn.strictMonoOn_of_injOn_Icc' min_le_max hi).imp
    StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn

theorem one_way (hg : MonotoneOn g (Icc 0 1) ∨ AntitoneOn g (Icc 0 1)) :
    Account g 0 1 (max (g 0 - g 1) 0) := by
  rcases hg with h|h
  · refine ⟨fun _ => 0,by simp,fun s t hs hst ht => ⟨le_rfl,?_⟩⟩
    linarith [h (show s ∈ Icc 0 1 from ⟨hs,hst.trans ht⟩) ⟨hs.trans hst,ht⟩ hst]
  refine ⟨fun t => -g t,?_,?_⟩
  · linarith [le_max_left (g 0 - g 1) 0]
  intro s t hs hst ht
  have hm := h (show s ∈ Icc 0 1 from ⟨hs,hst.trans ht⟩) ⟨hs.trans hst,ht⟩ hst
  constructor <;> linarith

theorem chord (hp : p ∈ frame) (hq : q ∈ frame) (he : p.1 = q.1)
    (hf : Continuous f)
    (h : ∀ y ∈ spanOpen p.2 q.2, deriv (fun z => f (p.1,z)) y ≠ 0) :
    Can f p q |p.2-q.2| (max (f p - f q) 0) := by
  let u := fun t : ℝ => p.2+t*(q.2-p.2)
  let γ := fun t => (p.1,u t)
  have hu (t) (ht : t ∈ Icc (0:ℝ) 1) : u t ∈ uIcc p.2 q.2 := by
    rw [mem_uIcc]
    unfold u
    rcases le_total p.2 q.2 with h'|h'
    · exact Or.inl ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
    exact Or.inr ⟨by nlinarith [ht.2],by nlinarith [ht.1]⟩
  have hm (t) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ yard := by
    refine ⟨?_,le_rfl⟩
    rw [← square_eq] at hp hq ⊢
    exact ⟨hp.1,ordConnected_Icc.uIcc_subset hp.2 hq.2 (hu t ht)⟩
  have ht : MonotoneOn u (Icc 0 1) ∨ AntitoneOn u (Icc 0 1) := by
    rcases le_total p.2 q.2 with hl|hl
    · left;intro s _ t _ hst;unfold u;nlinarith
    right;intro s _ t _ hst;unfold u;nlinarith
  have hv : MonotoneOn (f ∘ γ) (Icc 0 1) ∨ AntitoneOn (f ∘ γ) (Icc 0 1) := by
    rcases no_turn (hf.comp (continuous_const.prodMk continuous_id)) h with hl|hl
    · rcases ht with hi|hi
      · exact Or.inl (fun s hs t ht hst => hl (hu s hs) (hu t ht) (hi hs ht hst))
      exact Or.inr (fun s hs t ht hst => hl (hu t ht) (hu s hs) (hi hs ht hst))
    rcases ht with hi|hi
    · exact Or.inr (fun s hs t ht hst => hl (hu s hs) (hu t ht) (hi hs ht hst))
    exact Or.inl (fun s hs t ht hst => hl (hu t ht) (hu s hs) (hi hs ht hst))
  have h' := retime zero_le_one hm
    (show ContinuousOn (fun t : ℝ => t*|p.2-q.2|) (Icc 0 1) by fun_prop) (by
      intro x _ y _ hxy
      simp only [γ,u,span,sub_self,abs_zero,zero_add]
      rw [show p.2+x*(q.2-p.2)-(p.2+y*(q.2-p.2)) = (y-x)*(p.2-q.2) by ring,abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hxy),sub_mul]) (f := f) (one_way hv)
  simp only [Function.comp_apply,show γ 0 = p by simp [γ,u],show γ 1 = q by simp [γ,u,he],
    one_mul,zero_mul,sub_zero] at h'
  exact h'

theorem obstruction {T : Trip yard P Q d} (hf : Continuous f) (h : Shortest f d B)
    (hT : Account (f ∘ T.go) 0 d B) (hs : 0 ≤ s) (ht : t ≤ d)
    (hx : (T.go s).1 = (T.go t).1)
    (hc : ∃ r ∈ Icc s t, (T.go r).1 ≠ (T.go s).1) :
    ∃ y ∈ spanOpen (T.go s).2 (T.go t).2,
      deriv (fun z => f ((T.go s).1,z)) y = 0 := by
  by_contra! hn
  obtain ⟨r,hr,hne⟩ := hc
  have he := shortcut h hT hs (hr.1.trans hr.2) ht
    (chord (T.inside s).1 (T.inside t).1 hx hf hn)
  have hm := T.speed _ _ hr.1
  have ho := T.speed _ _ hr.2
  unfold span at hm ho
  linarith [abs_pos.mpr (sub_ne_zero.mpr hne.symm),abs_nonneg ((T.go r).1-(T.go t).1),
    abs_sub_le (T.go s).2 (T.go r).2 (T.go t).2]

end Descent
end Detours
