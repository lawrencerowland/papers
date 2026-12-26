import Detours.Reclock

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

variable {B C d e s t : ℝ} {p q r : Plane} {f : Plane → ℝ}

theorem Can.join (h : Can f p q d B) (h' : Can f q r e C) : Can f p r (d+e) (B+C) := by
  obtain ⟨T,w,hb,hw⟩ := h
  obtain ⟨U,v,hc,hv⟩ := h'
  let c := fun x => if x ≤ d then w x else w d + (v (x-d) - v 0)
  refine ⟨T.join U,c,?_,?_⟩
  · unfold c
    rw [if_pos T.nonneg]
    split
    next h =>
      have h0 : e = 0 := by linarith [U.nonneg]
      subst e
      simp only [add_zero];linarith
    rw [add_sub_cancel_left]
    linarith
  intro s t hs hst ht
  simp only [c,Function.comp_apply,Trip.join]
  by_cases h : t ≤ d
  · rw [if_pos h,if_pos (hst.trans h),if_pos h,if_pos (hst.trans h)]
    exact hw s t hs hst h
  rw [if_neg h,if_neg h]
  by_cases h' : s ≤ d
  · rw [if_pos h',if_pos h']
    obtain ⟨h1,h2⟩ := hw s d hs h' le_rfl
    obtain ⟨h3,h4⟩ := hv 0 (t-d) le_rfl (by linarith) (by linarith)
    simp only [Function.comp_apply,T.stop,U.start] at h2 h4
    constructor <;> linarith
  rw [if_neg h',if_neg h']
  obtain ⟨h1,h2⟩ := hv (s-d) (t-d) (by linarith) (by linarith) (by linarith)
  simp only [Function.comp_apply] at h2
  constructor <;> linarith

variable {T : Trip yard P Q d}

theorem cut_charge {w : ℝ → ℝ}
    (hw : ∀ s t, 0 ≤ s → s ≤ t → t ≤ d →
      w s ≤ w t ∧ (f ∘ T.go) s - (f ∘ T.go) t ≤ w t - w s)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d) :
    Can f (T.go s) (T.go t) (t-s) (w t - w s) := by
  refine ⟨T.slice hst,fun u => w (s+u),by simp,?_⟩
  intro u v hu huv hv
  exact hw (s+u) (s+v) (by linarith) (by linarith) (by linarith)

theorem shortcut (h : Shortest f d B) (hT : Account (f ∘ T.go) 0 d B)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d)
    (h' : Can f (T.go s) (T.go t) e (max (f (T.go s) - f (T.go t)) 0)) : t-s ≤ e := by
  obtain ⟨w,hb,hw⟩ := hT
  have h1 := cut_charge (T := T) (f := f) hw le_rfl hs (hst.trans ht)
  have h2 := cut_charge (T := T) (f := f) hw (hs.trans hst) ht le_rfl
  rw [T.start] at h1
  rw [T.stop] at h2
  obtain ⟨hm,hd⟩ := hw s t hs hst ht
  have he := h'.bigger (max_le hd (sub_nonneg.mpr hm))
  have hh := h _ (((h1.join he).join h2).bigger (by linarith))
  linarith

end Descent
end Detours
