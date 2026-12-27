import Climb.Barriers
import Climb.Images
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours Detours.Descent
namespace Climb


variable {f g : Plane → ℝ} {d b c l : ℝ} {i j : Bool}

/-- Transfer every minimising walk, even when there are ties. -/
def agreement (f g : Plane → ℝ) :=
  ∀ l : ℝ, 0 < l → ∀ d : ℝ, ∀ T : Trip frame P Q d, ∀ b : ℝ, winning f l T b →
    ∀ t ∈ Icc (0:ℝ) d, f (T.go t) = g (T.go t)

theorem transfer (hg : Admissible g) (h : agreement f g) (k : agreement g f)
    (hl : 0 < l) (T : Trip frame P Q d) (hf : winning f l T b) : winning g l T b := by
  have hb := bill_of_same T hf.1 (h l hl d T b hf)
  obtain ⟨e,a,hw⟩ := Price.exists_best hg hl
  obtain ⟨U,hU⟩ := hw.1
  have hc := bill_of_same (f := g) (b := a) U hU (k l hl e U a ⟨hU,hw⟩)
  exact ⟨hb,⟨T,hb⟩,fun v w h' => (hf.2.2 e a ⟨U,hc⟩).trans (hw.2 v w h')⟩

theorem all_prices (hf : Admissible f) (hg : Admissible g)
    (h : agreement f g) (k : agreement g f) : shares f g :=
  fun l hl d T b => ⟨⟨transfer hg h k hl T,transfer hf k h hl T⟩,h l hl d T b⟩

theorem cheaper (i : Bool) (hl : 0 < l) (hd : 4.4 ≤ d) (hb : 410 ≤ b) :
    ∃ e c, fits (hill i) e c ∧ e+l*c+1/15 ≤ d+l*b := by
  rcases le_total l (1/15) with h|h
  · exact ⟨4,415,fast i,by nlinarith⟩
  exact ⟨5,400,cheap i,by nlinarith⟩

theorem same_heights (i j : Bool) : agreement (hill i) (hill j) := by
  intro l hl d T b hw t ht
  have hb := base_min (admissible i) (pass i) hw.2.1
  have hd : d ≤ 5 := by nlinarith [hw.2.2 5 400 (cheap i)]
  by_contra he
  have hh := disputed hw.1 hd ht he
  obtain ⟨e,c,hc,hlt⟩ := cheaper i hl hh.1 hh.2
  linarith [hw.2.2 e c hc]

theorem same_choices (i j : Bool) : shares (hill i) (hill j) :=
  all_prices (admissible i) (admissible j) (same_heights i j) (same_heights j i)

theorem caps_A (hb : b ∈ Icc (411:ℝ) 414) :
    ∃ d, shortest (hill false) b d ∧ d ∈ Ioc (4.4:ℝ) 4.5 := by
  have h : fits (hill false) 4.5 b := fits_iff.mpr ((fits_iff.mp specialA).bigger hb.1)
  obtain ⟨d,hd⟩ := min_exists (smooth false).continuous h
  exact ⟨d,hd,early_A hd.1 hb.2,hd.2 _ h⟩

theorem caps_B (hb : b ∈ Icc (411:ℝ) 414) :
    ∃ d, shortest (hill true) b d ∧ d ∈ Ioc (4.6:ℝ) 4.7 := by
  have h : fits (hill true) 4.7 b := fits_iff.mpr ((fits_iff.mp (specialB true)).bigger hb.1)
  obtain ⟨d,hd⟩ := min_exists (smooth true).continuous h
  exact ⟨d,hd,early_B hd.1 hb.2,hd.2 _ h⟩

theorem missed (hb : b ∈ Icc (411:ℝ) 414) (h : shortest (hill i) b d)
    (j : Bool) (hc : fits (hill j) d c) (hl : 0 < l) :
    ∃ e a, fits (hill j) e a ∧ e+l*a+1/15 ≤ d+l*c := by
  have hd : d ≤ 4.7 := h.2 4.7 (fits_iff.mpr ((fits_iff.mp (specialB i)).bigger hb.1))
  apply cheaper j hl _ (short_range hc hd).le
  cases i
  · exact (early_A h.1 hb.2).le
  linarith [early_B h.1 hb.2]

theorem loses (hb : b ∈ Icc (411:ℝ) 414) (h : shortest (hill i) b d)
    (j : Bool) (hl : 0 < l) (c : ℝ) : ¬Price.best (hill j) l d c := by
  intro hw
  obtain ⟨e,a,ha,hh⟩ := missed hb h j hw.1 hl
  linarith [hw.2 e a ha]

theorem same_floors (i j : Bool) {a : ℝ} (ha : a ≤ 400) :
    dry (hill i) a = dry (hill j) a := by
  ext p
  have he := congrArg (fun t : ℝ => a ≤ t) (low_record i j p)
  simp only [le_min_iff,and_iff_left ha] at he
  exact and_congr_right fun _ => Iff.of_eq he

end Climb
