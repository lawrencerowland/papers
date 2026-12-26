import Detours.PriceLimit

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Price


open Descent

variable {f : Plane → ℝ} {R : ℝ → ℝ}

def gap (l : ℝ) := (l^((1:ℝ)/2))⁻¹

theorem gap_limit : Tendsto gap atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2))

theorem undo {l : ℝ} (hl : 0 < l) : (gap l)⁻¹ ^ 2 = l := by
  rw [gap,inv_inv,← Real.rpow_mul_natCast hl.le,
    show ((1:ℝ)/2)*↑(2:ℕ) = 1 by norm_num,Real.rpow_one]

theorem bracket (hf : Admissible f) :
    ∀ᶠ l : ℝ in atTop, ∀ d b, best f l d b →
      D f (gap l) ≤ d ∧ d ≤ D f l⁻¹+1 := by
  filter_upwards [small hf (by norm_num : (0:ℝ) < 1/2) zero_lt_one,
    eventually_gt_atTop 0] with l hs hl
  intro d b h
  have hd := (nonneg h.1).1
  have ht := (hs d b h).2
  have hw : 0 < l^((1:ℝ)/2) := by positivity
  have ha : l * gap l = l^((1:ℝ)/2) := by
    rw [gap,← div_eq_mul_inv,div_eq_iff hw.ne',← sq]
    simpa only [gap,inv_inv] using (undo hl).symm
  have hb : b ≤ 800-bestPass f + gap l := by
    have hh : b-(800-bestPass f) ≤ gap l :=
      le_of_mul_le_mul_left (by linarith : l*(b-(800-bestPass f)) ≤ l*gap l) hl
    linarith
  have hf' : fits f d (800-bestPass f + gap l) := by
    obtain ⟨T,hT⟩ := h.1
    exact ⟨T,account_iff.mp ((account_iff.mpr hT).bigger hb)⟩
  have h0 := allow hf hl h
  exact ⟨(attained_D hf (inv_pos.mpr hw)).2 _ hf',h0.1.trans h0.2⟩

theorem faster (hf : Admissible f)
    (h : ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, C*(1+|zoom R δ|) < D f δ) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ d b, best f l d b → C*(1+|R l|) < d := by
  filter_upwards [bracket hf, gap_limit.eventually (h C),eventually_gt_atTop 0] with l hx he hl
  intro d b hb
  rw [zoom,undo hl] at he
  exact he.trans_le (hx d b hb).1

theorem pair (R : ℝ → ℝ)
    (hR : ∀ p : ℝ, 0 < p → Tendsto (fun l : ℝ => R l/l^p) atTop (𝓝 0)) :
    ∃ f g, Admissible f ∧ Admissible g ∧ bestPass f = 400 ∧ bestPass g = 400 ∧
      Last.same f g ∧ (∀ p, min (f p) 400 = min (g p) 400) ∧
      (∀ a ≤ 400, Water.Detour.dry g a = Water.Detour.dry f a) ∧
      (∀ a t, crosses f a t ↔ crosses g a t) ∧
      (∀ l > (0:ℝ), ∀ d b, best f l d b → d ≤ 264) ∧
      ∀ C : ℝ, ∀ᶠ l : ℝ in atTop, ∀ d b, best g l d b → C*(1+|R l|) < d := by
  obtain ⟨u,hu,T,hw⟩ := Bank.outcome
  obtain ⟨f,G,hf,hp,_,hc,_,hG,_⟩ := hw (zoom R) (slow hR)
  obtain ⟨hg,hq,hs,ht,hm,hr,_,_,h⟩ := hG 0
  refine ⟨f,G 0,hf,hg,hp,hq,hs,ht,hm,hr,?_,faster hg h⟩
  intro l hl d b hb
  have hx : fits f u (800-bestPass f) := by
    rw [hp,show (800:ℝ)-400=400 by norm_num]
    exact ⟨T,hc⟩
  exact (cap_case hf hl hb hx).trans hu

/- Three abstract (distance, climb) choices. The cap selects only the
   middle one among the cheaper two by distance. No rate selects it. -/
theorem three :
    (11:ℝ) < 12 ∧ (10:ℝ) ≤ 11 ∧ (4:ℝ) < 5 ∧
    (1:ℝ) + 2*12 = 5 + 2*10 ∧
    (∀ l : ℝ, 1+l*12 < 4+l*11 ∨ 5+l*10 < 4+l*11) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  intro l
  rcases le_total l 2 with h|h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end Price
end Detours
