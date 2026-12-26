import Detours.PriceClosed

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Price


open Descent

variable {f : Plane → ℝ} {l C d b : ℝ}

theorem bounds (hl : 0 < l) (h : fits f d b) (hle : d + l*b ≤ C) :
    (d,b) ∈ Icc (0:ℝ) C ×ˢ Icc (0:ℝ) (C / l) := by
  obtain ⟨hd,hb⟩ := nonneg h
  exact ⟨⟨hd,by linarith [mul_nonneg hl.le hb]⟩,
         ⟨hb,(le_div_iff₀ hl).mpr (by linarith)⟩⟩

theorem exists_best (hf : Admissible f) (hl : 0 < l) : ∃ d b, best f l d b := by
  let r := D f 1
  let a := 800-bestPass f + 1
  have he : fits f r a := (attained_D hf zero_lt_one).1
  let cap := r + l*a
  let rect := Icc (0:ℝ) cap ×ˢ Icc (0:ℝ) (cap/l)
  let F : Set (ℝ × ℝ) := rect ∩ {p | fits f p.1 p.2 ∧ p.2 ≤ cap/l}
  have hc : IsCompact F :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (closed hf.smooth.continuous (cap/l))
  have h0 : (r,a) ∈ rect := bounds hl he le_rfl
  have h1 : (r,a) ∈ F := ⟨h0,he,h0.2.2⟩
  obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn ⟨_,h1⟩
    (show ContinuousOn (fun p : ℝ × ℝ => p.1+l*p.2) F by fun_prop)
  refine ⟨p.1,p.2,hp.2.1,?_⟩
  intro d b h
  rcases le_total (d+l*b) cap with ht|ht
  · have hw := bounds hl h ht
    exact hm (show (d,b) ∈ F from ⟨hw,h,hw.2.2⟩)
  · exact le_trans (hm h1) ht

/- No minimiser can spend unused headroom in either variable. -/
theorem tight (hl : 0 < l) (h : best f l d b) :
    (∀ t, fits f t b → d ≤ t) ∧ (∀ c, fits f d c → b ≤ c) := by
  constructor
  · intro t ht
    linarith [h.2 _ _ ht]
  intro c hc
  exact le_of_mul_le_mul_left (by linarith [h.2 _ _ hc] : l*b ≤ l*c) hl

theorem trade {l' d' b' : ℝ} (hl : 0 < l) (hll : l < l')
    (h : best f l d b) (h' : best f l' d' b') :
    d ≤ d' ∧ b' ≤ b := by
  have ha := h.2 _ _ h'.1
  have hb := h'.2 _ _ h.1
  have low : b' ≤ b :=
    le_of_mul_le_mul_left (by linarith : (l'-l)*b' ≤ (l'-l)*b) (sub_pos.mpr hll)
  exact ⟨by linarith [mul_le_mul_of_nonneg_left low hl.le],low⟩

theorem cap_case (hf : Admissible f) (hl : 0 < l) (h : best f l d b)
    {d₀ : ℝ} (h0 : fits f d₀ (800 - bestPass f)) : d ≤ d₀ := by
  linarith [h.2 _ _ h0,mul_le_mul_of_nonneg_left (minimum hf h.1) hl.le]

end Price
end Detours
