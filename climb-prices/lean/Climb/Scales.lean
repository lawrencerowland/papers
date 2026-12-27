import Climb.Menu
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

variable {l w ε : ℝ} {φ : ℝ → ℝ}

theorem separate (hε : ε ∈ Ioc (0:ℝ) 0.001) (h : menu N f g ε)
    (hl : 6.2/ε ≤ l) (ha : optimal N f (excess 412 l) a b)
    (hb : optimal N g (excess 412 l) d c) :
    a + excess 412 l b ≤ 8.2 ∧ 8.2 < d + excess 412 l c := by
  have hp := hε.1
  have hs := (div_le_iff₀ hp).mp hl
  have hr : 0 < l := lt_of_lt_of_le (by positivity : 0 < 6.2/ε) hl
  constructor
  · simpa only [fee_zero l (le_refl (412:ℝ)),add_zero] using ha.2 _ _ h.1
  by_contra! hh
  have hc := charge_bound hb.1 hr hh (by linarith [N.diag_range.1] : 8.2-2*N.diag ≤ l*ε)
  have hd := h.2.1 d (wait_until hb.1 le_rfl hc)
  have hu : 8.2 < 0.05/ε := (lt_div_iff₀ hp).mpr (by linarith [hε.2])
  linarith [fee_nonneg 412 c hr.le]

theorem too_cheap (hε : ε ∈ Ioc (0:ℝ) 0.001) (h : menu N f g ε)
    (hl : l ∈ Icc (0:ℝ) (0.03/ε^2)) (hb : optimal N g (excess 412 l) d c) :
    d + excess 412 l c < 0.05/ε ∧ ¬fitsR N g d (412+ε) ∧ 412+ε < c := by
  have hp := hε.1
  have hs := (le_div_iff₀ (sq_pos_of_pos hp)).mp hl.2
  have he : excess 412 l (412+1.25*ε) = l*(1.25*ε) := by
    rw [excess,add_sub_cancel_left,max_eq_left (by positivity)]
  have hh : d + excess 412 l c < 0.05/ε := by
    apply lt_of_le_of_lt (hb.2 _ _ h.2.2.2)
    rw [he,lt_div_iff₀ hp]
    linarith [hε.2]
  have hno : ¬fitsR N g d (412+ε) := fun hw => by
    linarith [h.2.1 d hw,fee_nonneg 412 c hl.1]
  exact ⟨hh,hno,lt_of_not_ge fun hw => hno (wait_until hb.1 le_rfl hw)⟩

theorem enough (hε : 0 < ε) (h : menu N f g ε) (hl : 0.12/ε^2 ≤ l)
    (hb : optimal N g (excess 412 l) d c) :
    c ≤ 412+ε ∧ 0.05/ε ≤ d ∧ d + excess 412 l c ≤ 0.12/ε := by
  have hs := (div_le_iff₀ (sq_pos_of_pos hε)).mp hl
  have ht : 0.12/ε ≤ l*ε := (div_le_iff₀ hε).mpr (by linarith)
  have hr : 0 < l := lt_of_lt_of_le (by positivity : 0 < 0.12/ε^2) hl
  have hh : d + excess 412 l c ≤ 0.12/ε := by
    simpa only [fee_zero l (by norm_num : (400:ℝ) ≤ 412),add_zero] using hb.2 _ _ h.2.2.1
  have hc := charge_bound hb.1 hr hh (by linarith [N.diag_range.1] : 0.12/ε-2*N.diag ≤ l*ε)
  exact ⟨hc,h.2.1 d (wait_until hb.1 le_rfl hc),hh⟩

theorem between_rates (hε : ε ∈ Ioc (0:ℝ) 0.001) : 6.2/ε < 0.03/ε^2 := by
  have hp := hε.1
  rw [sq,← div_div,div_lt_div_iff_of_pos_right hp,lt_div_iff₀ hp]
  linarith [hε.2]

theorem distinguished (hε : ε ∈ Ioc (0:ℝ) 0.001) (h : witness f g ε) (N : Ruler)
    (hl : l ∈ Icc (6.2/ε) (0.03/ε^2)) :
    ∃ a b d c, optimal N f (excess 412 l) a b ∧ optimal N g (excess 412 l) d c ∧
      a+excess 412 l b ≤ 8.2 ∧ 8.2 < d+excess 412 l c ∧ ¬fitsR N g d (412+ε) := by
  have hp := hε.1
  have hr : 0 ≤ l := le_trans (by positivity : 0 ≤ 6.2/ε) hl.1
  obtain ⟨a,b,ha⟩ := priced N h.1.1.1.1 412 hr
  obtain ⟨d,c,hb⟩ := priced N h.1.1.1.2.1 412 hr
  obtain ⟨h₁,h₂⟩ := separate hε (h.2.2 N).1 hl.1 ha hb
  exact ⟨a,b,d,c,ha,hb,h₁,h₂,(too_cheap hε (h.2.2 N).1 ⟨hr,hl.2⟩ hb).2.1⟩

end Climb.Map
