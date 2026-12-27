import Climb.Admissible
import Detours.PriceChoice
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours Detours.Descent
namespace Climb


variable {x a b d B : ℝ} {f : Plane → ℝ} {γ : ℝ → Plane}

theorem leg (h : a ≤ b) (hi : ∀ t ∈ Icc a b, γ t ∈ frame)
    (hs : ∀ s t, s ≤ t → span (γ s) (γ t) ≤ t-s)
    (hm : MonotoneOn (f ∘ γ) (Icc a b) ∨ AntitoneOn (f ∘ γ) (Icc a b))
    (hc : 0 ≤ B) (hh : f (γ a) - f (γ b) ≤ B) :
    Can f (γ a) (γ b) (b-a) B := by
  apply retime (v := fun t => t) h (fun t ht => ⟨hi t ht,le_rfl⟩) continuous_id.continuousOn
    (fun s _ t _ => hs s t)
  rcases hm with hm|hm
  · refine ⟨fun _ => 0,by simp [hc],?_⟩
    intro s t ha hst hb
    exact ⟨le_rfl,by linarith [hm ⟨ha,hst.trans hb⟩ ⟨ha.trans hst,hb⟩ hst]⟩
  refine ⟨fun t => -(f ∘ γ) t,by simp only [Function.comp_apply]; linarith,?_⟩
  intro s t ha hst hb
  exact ⟨neg_le_neg (hm ⟨ha,hst.trans hb⟩ ⟨ha.trans hst,hb⟩ hst),by linarith⟩

theorem up_column {i : Bool} (hx : |x| ≤ 1.6) (ha : -2 ≤ a) (hb : b ≤ 2) (h : a ≤ b)
    (hm : MonotoneOn (raw i x) (Icc a b) ∨ AntitoneOn (raw i x) (Icc a b))
    (hc : 0 ≤ B) (hh : raw i x a - raw i x b ≤ B) :
    Can (hill i) (x,a) (x,b) (b-a) B := by
  have hu : x ∈ strip := ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
  apply leg (γ := fun t => (x,t)) h
    (fun _ ht => on_frame hu ⟨ha.trans ht.1, ht.2.trans hb⟩) _ _ hc
  · simpa only [hill,edge_one hx,one_mul] using hh
  · intro s t hst
    simp [span,abs_of_nonpos (sub_nonpos.mpr hst)]
  simpa only [Function.comp_def,hill,edge_one hx,one_mul] using hm

theorem head_east (i : Bool) (hx : x ∈ Icc (1:ℝ) 1.5) :
    Can (hill i) P (x,-1) (x-(-1)) (800-top (-1) x) := by
  have he (t) (ht : t ∈ Icc (-1:ℝ) x) : hill i (t,-1) = top (-1) t := by
    have ht' : |t| ≤ 1.6 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2,hx.2]⟩
    simp only [hill,edge_one ht',at0R,one_mul]
  apply leg (γ := fun t => (t,-1)) (by linarith [hx.1] : -1 ≤ x)
  · intro t ht
    exact on_frame ⟨by linarith [ht.1],by linarith [ht.2,hx.2]⟩ (by norm_num [strip])
  · intro s t hst
    simp [span,abs_of_nonpos (sub_nonpos.mpr hst)]
  · right
    intro s hs t ht hst
    simp only [Function.comp_apply,he s hs,he t ht,top]
    nlinarith [hs.1]
  · unfold top
    nlinarith [sq_nonneg (x- -1)]
  rw [show ((-1:ℝ),(-1:ℝ)) = P by rfl,peakL,he x ⟨by linarith [hx.1],le_rfl⟩]

theorem turn_west (i : Bool) (hx : x ∈ Icc (1:ℝ) 1.5) :
    Can (hill i) (x,1) Q (x-1) 0 := by
  have he (t) (ht : t ∈ Icc (-x) (-1)) : hill i (-t,1) = top 1 (-t) := by
    have ht' : |-t| ≤ 1.6 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1,hx.2]⟩
    simp only [hill,edge_one ht',at4R,one_mul]
  have hu : -x ≤ -1 := neg_le_neg hx.1
  have hm : MonotoneOn (hill i ∘ (fun t => (-t,1))) (Icc (-x) (-1)) := by
    intro s hs t ht hst
    simp only [Function.comp_apply,he s hs,he t ht,top]
    nlinarith [ht.2]
  have hh := leg (γ := fun t => (-t,1)) (f := hill i) hu (fun t ht =>
    on_frame ⟨by linarith [ht.2],by linarith [ht.1,hx.2]⟩ (by norm_num [strip]))
    (by intro s t hst; simp [span]; rw [abs_of_nonneg (by linarith : 0 ≤ -s+t)]; linarith) (Or.inl hm)
    (le_refl 0) (sub_nonpos.mpr (hm ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu))
  simpa only [neg_neg,show -1 - -x = x-1 by ring] using hh

end Climb
