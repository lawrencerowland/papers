import Climb.Tariff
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

/-- Even a bounded nondecreasing tariff has a winner. A slope bound lets us
truncate the budget of every competitive offer at a common finite value. -/
theorem offer (N : Ruler) (hf : Admissible f) (hc : Continuous φ) (hm : Monotone φ) :
    ∃ d c, optimal N f φ d c := by
  obtain ⟨r,a,h,_⟩ := optimum N hf zero_lt_one
  obtain ⟨L,hL,hb⟩ := cap_bill N hf
  let cap := r + φ a - φ 0
  let R := Icc (0:ℝ) cap ×ˢ Icc (0:ℝ) (L*cap)
  let F := R ∩ {p : ℝ × ℝ | fitsR N f p.1 p.2}
  have hF : IsCompact F :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (closed N hf.smooth.continuous)
  have trim (e c) (he : fitsR N f e c) (hs : e+φ c ≤ r+φ a) :
      ∃ p ∈ F, p.1+φ p.2 ≤ e+φ c := by
    obtain ⟨hd,hc'⟩ := minimum N he
    have hu : e ≤ cap := by unfold cap; linarith [hm hc']
    rcases le_total c (L*cap) with hi|hi
    · exact ⟨(e,c),⟨⟨⟨by linarith,hu⟩,hc',hi⟩,he⟩,le_rfl⟩
    have hz := mul_le_mul_of_nonneg_left hu hL
    obtain ⟨T,_⟩ := he
    exact ⟨(e,L*e),⟨⟨⟨by linarith,hu⟩,mul_nonneg hL T.nonneg,hz⟩,T,hb e T⟩,
      add_le_add le_rfl (hm (hz.trans hi))⟩
  obtain ⟨q,hq,hq'⟩ := trim r a h le_rfl
  obtain ⟨p,hp,hmin⟩ := hF.exists_isMinOn ⟨_,hq⟩
    ((continuous_fst.add (hc.comp continuous_snd)).continuousOn)
  refine ⟨p.1,p.2,hp.2,?_⟩
  intro e c he
  rcases le_total (e+φ c) (r+φ a) with hi|hi
  · obtain ⟨s,hs,hl⟩ := trim e c he hi
    exact (hmin hs).trans hl
  exact (hmin hq).trans (hq'.trans hi)

theorem priced (N : Ruler) (hf : Admissible f) (w : ℝ) (hl : 0 ≤ l) :
    ∃ d c, optimal N f (excess w l) d c := offer N hf (fee_cont w l) (fee_mono w hl)

theorem unaltered {T : Journey N P Q d} (h : succeeds f φ T c)
    (he : ∀ t ∈ Icc (0:ℝ) d, f (T.go t) = g (T.go t))
    (hs : ∃ e a, optimal N g φ e a ∧ fitsR N f e a) : succeeds g φ T c := by
  obtain ⟨e,a,hw,hf⟩ := hs
  have hb := change_map h.1 he
  exact ⟨hb,⟨T,T.bill.mp hb⟩,fun v w hv => (h.2.2 _ _ hf).trans (hw.2 v w hv)⟩

def same_on (N : Ruler) (f g : Plane → ℝ) (φ : ℝ → ℝ) :=
  ∀ d : ℝ, ∀ T : Journey N P Q d, ∀ c : ℝ, succeeds f φ T c →
    ∀ t ∈ Icc (0:ℝ) d, f (T.go t) = g (T.go t)

theorem both_offers (hg : Admissible g) (hc : Continuous φ) (hm : Monotone φ)
    (h : same_on N g f φ) : ∃ e a, optimal N g φ e a ∧ fitsR N f e a := by
  obtain ⟨e,a,hw⟩ := offer N hg hc hm
  obtain ⟨T,ht⟩ := hw.1
  have hh := T.bill.mpr ht
  exact ⟨e,a,hw,T,T.bill.mp (change_map hh (h e T a ⟨hh,hw⟩))⟩

theorem transfer_offers (hf : Admissible f) (hg : Admissible g) (hc : Continuous φ) (hm : Monotone φ)
    (h : same_on N f g φ) (h' : same_on N g f φ) : matching N f g φ := by
  intro d T c
  exact ⟨⟨fun u => unaltered u (h d T c u) (both_offers hg hc hm h'),
    fun u => unaltered u (h' d T c u) (both_offers hf hc hm h)⟩,h d T c⟩

end Climb.Map
