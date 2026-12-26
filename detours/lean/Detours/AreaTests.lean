import Detours.DryMaps

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal symmDiff
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Readings

open Waves Collection

variable {f g : Plane → ℝ} {M : Set (ℝ × ℝ≥0)} {T : Set ℝ} {s d a ε : ℝ}

def fromBelow (T : Set ℝ) (s : ℝ) :=
  ∀ r > (0:ℝ), ∃ a ∈ T, s-r < a ∧ a ≤ s

def answers (T : Set ℝ) (f g : Plane → ℝ) (d : ℝ) :=
  ∀ a ∈ T, crosses f a d ↔ crosses g a d

theorem transfer (hg : Admissible g) (h : fromBelow T s)
    (ha : answers T f g d) (hx : crosses f s d) : crosses g s d := by
  apply close_floor hg.smooth.continuous
  intro δ hδ
  obtain ⟨a,hat,h₁,h₂⟩ := h _ hδ
  exact lower ((ha _ hat).mp (lower hx h₂)) h₁.le

theorem equal_answers (hf : Admissible f) (hg : Admissible g)
    (hs : s ∈ Ioo (0:ℝ) 800) (ha : accurate M s ∨ fromBelow T s)
    (hm : fits M f g) (ht : answers T f g d) :
    crosses f s d ↔ crosses g s d := by
  rcases ha with h|h
  · unfold crosses
    rw [recover hf hg hs h hm]
  exact ⟨transfer hg h ht,transfer hf h (fun a hu => (ht a hu).symm)⟩

theorem on_foot (h : crosses f a d) : a ∈ floors f := by
  obtain ⟨X,Y,hw,hx,_⟩ := walk_of_trip h.some
  exact ⟨X,Y,hw,hx⟩

theorem no_trip (hs : bestPass f = s) (ha : s < a) : ¬ crosses f a d := by
  intro h
  have hb : a ≤ bestPass f := le_csSup (floors_bdd f) (on_foot h)
  exact ha.not_ge (hb.trans_eq hs)

theorem patch_width (h : Local ε f g) (he : 0 < ε) (a : ℝ) :
    volume (Water.Detour.dry f a ∆ Water.Detour.dry g a) ≤ ENNReal.ofReal (4*ε) := by
  let J : Set Plane := Icc (0:ℝ) ε ×ˢ Icc (-2:ℝ) 2
  have hi : Water.Detour.dry f a ∆ Water.Detour.dry g a ⊆ J := by
    intro p hp
    have hp' : p ∈ frame ∧ f p ≠ g p := by
      rcases Set.mem_symmDiff.mp hp with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact ⟨hx.1,fun heq => hy ⟨hx.1,hx.2.trans_eq heq⟩⟩
      · exact ⟨hx.1,fun heq => hy ⟨hx.1,hx.2.trans_eq heq.symm⟩⟩
    have hs := (h p hp'.2).1
    exact ⟨⟨hs.1.le,hs.2.le⟩,hp'.1.1.2,hp'.1.2.2⟩
  refine (measure_mono (μ:=volume) hi).trans_eq ?_
  rw [show J = Icc (0:ℝ) ε ×ˢ Icc (-2:ℝ) 2 from rfl,Measure.volume_eq_prod,
    Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,sub_zero,
    show (2:ℝ)- -2 = 4 by norm_num,mul_comm (4:ℝ),ENNReal.ofReal_mul he.le]

theorem map_gap (h : ¬ accurate M 400) :
    ∃ r > (0:ℝ), ∀ m ∈ M, r ≤ |m.1-400| ∨ r ≤ (m.2:ℝ) := by
  unfold accurate at h
  push Not at h
  obtain ⟨r,hr,H⟩ := h
  refine ⟨r,hr,?_⟩
  intro m hm
  exact or_iff_not_imp_left.mpr fun he => H m hm (lt_of_not_ge he)

theorem test_gap (h : ¬ fromBelow T 400) :
    ∃ r > (0:ℝ), ∀ a ∈ T, a ≤ 400 → r ≤ |a-400| := by
  unfold fromBelow at h
  push Not at h
  obtain ⟨r,hr,H⟩ := h
  refine ⟨r,hr,?_⟩
  intro a ha ht
  have hl : a ≤ 400-r := le_of_not_gt fun h' => ht.not_gt (H a ha h')
  rw [abs_of_nonpos (sub_nonpos.mpr ht)]
  linarith

theorem accepts (h : ¬ accurate M 400) (h' : ¬ fromBelow T 400) :
    ∃ r > (0:ℝ), ∀ (f g : Plane → ℝ), bestPass f = 400 → bestPass g = 400 →
      Local r f g → fits M f g ∧ ∀ d : ℝ, answers T f g d := by
  obtain ⟨u,hu,uh⟩ := map_gap h
  obtain ⟨v,hv,vh⟩ := test_gap h'
  let r := min (u/4) v
  have hr : 0 < r := lt_min (by positivity) hv
  have hr' : r ≤ u/4 := min_le_left _ _
  refine ⟨r,hr,?_⟩
  intro f g hf hg hl
  constructor
  · intro m hm
    rcases uh m hm with hx|hx
    · rw [hl.water hr (show r ≤ |m.1-400| by linarith)]
      simp
    exact le_trans (patch_width hl hr _) (ENNReal.ofReal_le_ofReal (by linarith))
  intro d a ha
  rcases le_or_gt a 400 with hx|hx
  · unfold crosses
    rw [hl.water hr ((min_le_right (u/4) v).trans (vh a ha hx))]
  exact iff_of_false (no_trip hf hx) (no_trip hg hx)
end Readings
end Detours
