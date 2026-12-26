import Water.Guide

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Thread
open Paired Paired.Sard

open Last

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}


/-! The threshold for a continuous walk is inclusive. The next
module tests whether it remains inclusive for rectifiable travel. -/

theorem large_pos (h : 0 < gain u) : 99 < u := by
  by_contra! he
  have hz : gain u = 0 := smoothTransition.zero_of_nonpos (sub_nonpos.mpr he)
  exact h.ne' hz

theorem both (hu : u ≠ 0) (hb : 0 < y) :
    (∃ t ∈ Ioc (0:ℝ) y, centre u t = gain u/8) ∧
    (∃ t ∈ Ioc (0:ℝ) y, centre u t = -(gain u/8)) := by
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := Last.two_sides hu
    (lt_min hb (by norm_num : (0:ℝ)<1/128))
  have he (r : ℝ) (hr : r ≤ min y (1/128)) : centre u r = gain u * east u r := by
    have hx := hr.trans (min_le_right _ _)
    rw [centre_near _ hx,wave,east,smoothTransition.zero_of_nonpos
      (by linarith : 2*r-1 ≤ 0),smoothTransition.zero_of_nonpos
      (by linarith : 128*r-1 ≤ 0)]
    ring
  exact ⟨⟨a,⟨ha.1,ha.2.trans (min_le_left _ _)⟩,by rw [he a ha.2,ha'];ring⟩,
    ⟨b,⟨hb.1,hb.2.trans (min_le_left _ _)⟩,by rw [he b hb.2,hb'];ring⟩⟩

theorem centred {c b ε : ℝ} {X Y : ℝ → ℝ} (hu : u ≠ 0) (hb : 0 < b)
    (hw : Walk X Y) (hf : ∀ t ∈ times, 400 ≤ bank u (X t,Y t))
    (visit : ∀ r ∈ Ioc (0:ℝ) b, ∃ t ∈ times, Y t = r ∧ |X t-c| < ε) :
    |c| < 1/16 + ε - gain u/8 := by
  have hv (r : ℝ) (hr : r ∈ Ioc (0:ℝ) b) : |centre u r-c| < 1/16+ε := by
    obtain ⟨t,ht,rfl,hx⟩ := visit r hr
    have hy := trap (u := setting u (Y t)) ⟨hr.1,(hw.2.2.2.2.2.2 t ht).2.2⟩ (hf t ht)
    rw [row] at hy
    rw [abs_lt] at hx hy ⊢
    constructor <;> linarith
  obtain ⟨⟨a,ha,hA⟩,⟨d,hd,hD⟩⟩ := both hu hb
  have hp := hv a ha
  have hn := hv d hd
  rw [hA,abs_lt] at hp
  rw [hD,abs_lt] at hn
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem continuous_iff (u : ℝ) : 400 ∈ floors (terrain u) ↔ gain u ≤ 1/2 := by
  refine ⟨?_,can_cross⟩
  rw [terrain,move_floors,move_floors]
  rintro ⟨X,Y,hw,hf⟩
  by_contra! hn
  have hp := large_pos (show 0 < gain u by linarith)
  obtain ⟨c,b,hb,h⟩ := last_visit hw (show 0 < gain u/8-1/16 by linarith)
  linarith [centred (show u ≠ 0 by linarith) hb hw hf h,abs_nonneg c]

theorem half_gain : gain (199/2) = 1/2 := by
  rw [gain,show (199:ℝ)/2-99 = 1/2 by norm_num,step_half]

theorem dial (u : ℝ) : gain u ≤ 1/2 ↔ u ≤ 199/2 := by
  constructor
  · intro he
    by_contra! hn
    have h₁ : 1/2 < S (min 1 (u-99)) := by
      rw [← step_half]
      exact step_strict (by norm_num) ⟨le_min zero_le_one (by linarith),min_le_left _ _⟩
        (lt_min (by norm_num) (by linarith))
    exact h₁.not_ge ((smoothTransition.monotone (min_le_right _ _)).trans he)
  intro he
  exact (smoothTransition.monotone (show u-99 ≤ 199/2-99 by linarith)).trans_eq half_gain


theorem dial_lt (u : ℝ) : gain u < 1/2 ↔ u < 199/2 := by
  constructor
  · intro h
    by_contra! hn
    exact h.not_ge (half_gain ▸ (show gain (199/2) ≤ gain u from
      smoothTransition.monotone (show 199/2-99 ≤ u-99 by linarith)))
  intro h
  rcases le_or_gt u 99 with hn|hn
  · rw [gain,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hn)];norm_num
  rw [gain,← step_half]
  exact step_strict ⟨by linarith,by linarith⟩ (by norm_num) (by linarith)

end Water.Thread
