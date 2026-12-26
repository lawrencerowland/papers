import Detours.Ordered

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

/-- A change of the vertical scale which fixes the summits, rim and pass. -/
structure Relabel (h : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  order : StrictMono h
  bottom : h 0 = 0
  pass : h 400 = 400
  top : h 800 = 800

variable {f : Plane → ℝ} {h : ℝ → ℝ}

theorem Relabel.terrain (H : Relabel h) (hf : Admissible f) : Admissible (h ∘ f) := by
  refine ⟨H.smooth.comp hf.smooth,?_,?_,?_,?_,?_⟩
  · intro p hp hn
    rw [Function.comp_apply,hf.rim p hp hn,H.bottom]
  · intro p hp
    exact H.bottom.symm.trans_lt (H.order (hf.pos p hp))
  · rw [Function.comp_apply,hf.left,H.top]
  · rw [Function.comp_apply,hf.right,H.top]
  intro p hp
  rw [← hf.maxima p hp]
  change (∀ᶠ q in 𝓝[frame] p, h (f q) ≤ h (f p)) ↔ ∀ᶠ q in 𝓝[frame] p, f q ≤ f p
  simp only [H.order.le_iff_le]

theorem Relabel.walk (H : Relabel h) (f : Plane → ℝ) (t : ℝ) :
    h t ∈ floors (h ∘ f) ↔ t ∈ floors f := by
  simp only [floors,mem_setOf, Function.comp_apply,H.order.le_iff_le]

theorem Relabel.distance (H : Relabel h) (f : Plane → ℝ) (t d : ℝ) :
    crosses (h ∘ f) (h t) d ↔ crosses f t d := by
  have he : Water.Detour.dry (h ∘ f) (h t) = Water.Detour.dry f t := by
    ext p
    simp only [Water.Detour.dry,mem_setOf,Function.comp_apply,H.order.le_iff_le]
  rw [crosses,he]
  rfl

theorem Relabel.floor (H : Relabel h) (hf : Admissible f) (hs : bestPass f = 400) :
    bestPass (h ∘ f) = 400 := by
  have hg := H.terrain hf
  have hit {t : ℝ} (ht : t ∈ Icc 0 800) : ∃ z, h z = t := by
    have h' : t ∈ Icc (h 0) (h 800) := by rwa [H.bottom,H.top]
    obtain ⟨z,_,hz⟩ := intermediate_value_Icc (show (0:ℝ)≤800 by norm_num)
      H.smooth.continuous.continuousOn h'
    exact ⟨z,hz⟩
  apply le_antisymm
  · apply csSup_le (floors_nonempty hg)
    intro t ht
    rcases le_total t 0 with h₀|h₀
    · linarith
    have hb : t ≤ bestPass (h ∘ f) := le_csSup (floors_bdd _) ht
    obtain ⟨z,rfl⟩ := hit ⟨h₀,hb.trans (pass_inside hg).2.le⟩
    have hz : z ≤ bestPass f := le_csSup (floors_bdd _) ((H.walk f z).mp ht)
    exact (H.order.monotone (hz.trans_eq hs)).trans_eq H.pass
  obtain ⟨z,hz⟩ := hit (Ioo_subset_Icc_self (pass_inside hg))
  have hh : bestPass f ≤ z := by
    apply csSup_le (floors_nonempty hf)
    intro t ht
    apply H.order.le_iff_le.mp
    rw [hz]
    exact le_csSup (floors_bdd _) ((H.walk f t).mpr ht)
  exact H.pass.symm.le.trans ((H.order.monotone (hs.symm.le.trans hh)).trans_eq hz)

theorem label_close {x y : ℕ → ℝ} (hx : Levels x) (hy : Levels y) {r : ℝ}
    (hr : 0 < r) (hb : r ≤ 1) (hx₀ : x 0 = 400-r) (hy₀ : y 0 = 400-r)
    (h : ContDiff ℝ ∞ (series x y)) :
    Relabel (label x y r) ∧
    (∀ t, 2*r ≤ |t-400| → label x y r t = t) ∧
    (∀ t, |label x y r t - t| ≤ 2*r) := by
  have hi {s : ℝ} := outside hx hy (hx₀.trans hy₀.symm) hr (s:=s)
  have hm := ordered_label hx hy hr
  have hp := label_top hx hy hr
  have ho (t : ℝ) (ht : 2*r ≤ |t-400|) : label x y r t = t := by
    apply hi
    rcases le_abs.mp ht with h|h
    · right;linarith
    left;linarith
  refine ⟨⟨label_smooth x y r h,hm,hi (Or.inl (by linarith)),hp,
    hi (Or.inr (by linarith))⟩,ho,?_⟩
  intro t
  have ha : label x y r (400-2*r) = 400-2*r := hi (Or.inl (by linarith))
  have hc : label x y r (400+2*r) = 400+2*r := hi (Or.inr (by linarith))
  rcases le_or_gt (2*r) |t-400| with h'|h'
  · rw [ho _ h',sub_self,abs_zero];positivity
  rw [abs_lt] at h'
  rw [abs_le]
  rcases le_total t 400 with ht|ht
  · have hm' := hm.monotone (show 400-2*r ≤ t by linarith)
    constructor <;> linarith [hm.monotone ht]
  have hm' := hm.monotone (show t ≤ 400+2*r by linarith)
  constructor <;> linarith [hm.monotone ht]

end Jump
end Detours
