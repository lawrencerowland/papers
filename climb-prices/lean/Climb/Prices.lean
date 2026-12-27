import Climb.Away
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

open Climb.Ring

def safe (N : Ruler) (f g : Plane → ℝ) :=
  ∀ l : ℝ, 0 < l → ∀ d : ℝ, ∀ T : Journey N P Q d, ∀ b : ℝ, winsR f l T b →
    ∀ t ∈ Icc (0:ℝ) d, f (T.go t) = g (T.go t)

theorem change_map {T : Journey N P Q d} (h : billedR f T b)
    (he : ∀ t ∈ Icc (0:ℝ) d, f (T.go t) = g (T.go t)) : billedR g T b := by
  apply T.equiv.mpr
  apply bill_of_same T.slow (T.equiv.mp h)
  intro t ht
  exact he (t/2) ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem map_winner {l : ℝ} (hg : Admissible g) (h : safe N f g) (k : safe N g f)
    (hl : 0 < l) (T : Journey N P Q d) (hf : winsR f l T b) : winsR g l T b := by
  have hb := change_map hf.1 (h l hl d T b hf)
  obtain ⟨e,a,hw⟩ := optimum N hg hl
  obtain ⟨U,hU⟩ := hw.1
  have hc := U.bill.mpr hU
  have ha := change_map hc (k l hl e U a ⟨hc,hw⟩)
  exact ⟨hb,⟨T,T.bill.mp hb⟩,fun v w h' =>
    (hf.2.2 e a ⟨U,U.bill.mp ha⟩).trans (hw.2 v w h')⟩

def scaled (η : ℝ) (k : ℕ) := η*(4+3*(k:ℝ)) ≤ 0.003

theorem invisible (N : Ruler) (he : Small η) (hk : scaled η k) (i j) :
    safe N (land k η i) (land k η j) := by
  intro l hl d T c hw s hs
  by_contra h
  obtain ⟨hd,hb⟩ := both_bounds he hw.1 hs h
  rcases le_total l ((4+3*(k:ℝ))/10) with hlow|hlow
  · have hf := hw.2.2 _ _ (quick_walk N he k i)
    have h₀ := mul_le_mul_of_nonneg_left hlow he.1.le
    have h₁ := mul_le_mul_of_nonneg_left hb hl.le
    unfold scaled at hk
    linarith
  have hf := hw.2.2 _ _ (from_coord N (common_walk k he i))
  have h₀ : 410 ≤ c := by linarith [he.2]
  linarith [mul_le_mul_of_nonneg_left h₀ hl.le,length_bound k,(minimum N hw.2.1).1]

theorem every (N : Ruler) (he : Small η) (hk : scaled η k) (i j) :
    shareR N (land k η i) (land k η j) := by
  have h := invisible N he hk i j
  have h' := invisible N he hk j i
  exact fun l hl d T b => ⟨⟨map_winner (Ring.admissible he k j) h h' hl T,
    map_winner (Ring.admissible he k i) h' h hl T⟩,h l hl d T b⟩

end Climb.Map
