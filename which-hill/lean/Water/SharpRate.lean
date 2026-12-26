import Water.Axes

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff
namespace Water.Precision
open Paired Paired.Sard Paired.Layout
open Spiral Wrap
open Trade

/-! A matching lower bound. One Lipschitz constant works for every
size of the direction list. The lower bound is for particular lists,
including odd equally spaced grids, and the complete line laws. -/

def initial := speedFactor / (100000:ℝ)^2

theorem initial_pos : 0 < initial := div_pos factor_range.1 (by norm_num)

theorem polygon_gap {m : ℕ} (hm : Odd m) :
    (polygon hm).δ = initial/(m:ℝ)^2 := by
  have hh := lift_eq (polygon hm) true
  rw [Board.lift_true] at hh
  refine hh.trans ?_
  change (spacing m)^2 * speedFactor = _
  rw [initial,spacing,div_pow,mul_pow]
  ring

theorem polygon_data {m : ℕ} (hm : Odd m) :
    let G := Grade.plain (polygon hm)
    Shared (G.mountain false) (G.mountain true) 200 (200+initial/(m:ℝ)^2) ∧
    ∀ p ∈ bearings m, ∀ c, Scan.traceLaw (G.mountain false) p c =
      Scan.traceLaw (G.mountain true) p c := by
  let G := Grade.plain (polygon hm)
  have hf := G.mountain_ok false
  have hg := G.mountain_ok true
  have hc := Trade.columns hf.smooth.continuous hg.smooth.continuous (G.chord (vertical_match hm))
  have h0 : G.floorLine false = 200 := by change (200:ℝ)+0 = 200;ring
  have h1 : G.floorLine true = 200+initial/(m:ℝ)^2 := by
    change 200+(polygon hm).δ = _
    rw [polygon_gap]
  constructor
  · rw [← h1,← h0]
    exact ⟨hf,hg,G.pass false,G.pass true,G.reached false,G.reached true,G.descent false,
      G.descent true,hc.law hf.smooth.continuous hg.smooth.continuous,hc,G.gap,G.gap_pos,G.images⟩
  intro p hp c
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  rw [← Trade.chart,← Trade.chart]
  exact G.chord (match_direction hm (Finset.mem_range.mp hi)) _

theorem odd_grids :
    ∃ L : ℝ, 0 < L ∧ ∀ m : ℕ, Odd m →
      (bearings m).card = m ∧ ∃ f g, Scan.Slope L f ∧ Scan.Slope L g ∧
        Shared f g 200 (200+initial/(m:ℝ)^2) ∧
        ∀ p ∈ bearings m, ∀ c, Scan.traceLaw f p c = Scan.traceLaw g p c := by
  obtain ⟨L,hL,hu⟩ := uniform_slope (3*π/4)
  refine ⟨L,hL,fun m hm => ⟨bearings_card m,?_⟩⟩
  exact ⟨_,_,hu (polygon hm) rfl false,hu (polygon hm) rfl true,polygon_data hm⟩

theorem next_odd (m : ℕ) (hm : 0 < m) : ∃ n, Odd n ∧ m ≤ n ∧ n ≤ 2*m := by
  by_cases h : Odd m
  · exact ⟨m,h,le_rfl,by omega⟩
  exact ⟨m+1,Nat.odd_add_one.mpr h,by omega,by omega⟩

theorem lower_rate :
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧ ∀ m : ℕ, 0 < m →
      ∃ (P : Finset ℝ) (f g : Plane → ℝ) (b : ℝ),
        P.card = m ∧ Scan.Slope L f ∧ Scan.Slope L g ∧ Shared f g 200 b ∧
        c/(m:ℝ)^2 ≤ b-200 ∧
        ∀ p ∈ P, ∀ x, Scan.traceLaw f p x = Scan.traceLaw g p x := by
  obtain ⟨L,hL,h⟩ := odd_grids
  refine ⟨L,initial/4,hL,div_pos initial_pos (by norm_num),?_⟩
  intro m hm
  obtain ⟨n,hn,hl,hu⟩ := next_odd m hm
  obtain ⟨he,f,g,hf,hg,hfg,hlaw⟩ := h n hn
  obtain ⟨P,hP,hm'⟩ := Finset.exists_subset_card_eq (hl.trans_eq he.symm)
  refine ⟨P,f,g,_,hm',hf,hg,hfg,?_,fun p hp => hlaw p (hP hp)⟩
  rw [add_sub_cancel_left]
  have h₀ : 0 < n := hm.trans_le hl
  have h₂ : (n:ℝ) ≤ 2*m := by exact_mod_cast hu
  have hv := initial_pos
  field_simp
  nlinarith

/-- A set of possible sizes of the ambiguity *over* surveys with m
directions. The first component includes the cameras and full line laws.
The larger set permits just the totals. -/
def fullGaps (L : ℝ) (m : ℕ) : Set ℝ :=
  {r | ∃ (P : Finset ℝ) (f g : Plane → ℝ) (a b : ℝ),
    P.card = m ∧ Scan.Slope L f ∧ Scan.Slope L g ∧ Shared f g a b ∧
    (∀ p ∈ P, ∀ x, Scan.traceLaw f p x = Scan.traceLaw g p x) ∧ r = |a-b|}

def meanGaps (L : ℝ) (m : ℕ) : Set ℝ :=
  {r | ∃ (P : Finset ℝ) (f g : Plane → ℝ),
    P.card = m ∧ Scan.Slope L f ∧ Scan.Slope L g ∧ Admissible f ∧ Admissible g ∧
    (∀ p ∈ P, ∀ x, Scan.total f p x = Scan.total g p x) ∧
    r = |bestPass f-bestPass g|}

theorem full_sub (L : ℝ) (m : ℕ) : fullGaps L m ⊆ meanGaps L m := by
  rintro r ⟨P,f,g,a,b,h1,h2,h3,⟨hf,hg,ha,hb,_⟩,he,rfl⟩
  exact ⟨P,f,g,h1,h2,h3,hf,hg,fun p hp x =>
    Scan.from_law hf.smooth.continuous hg.smooth.continuous (he p hp x),by rw [ha,hb]⟩

theorem sharp_rate :
    ∃ L c C : ℝ, 0 < L ∧ 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 0 < m →
      c/(m:ℝ)^2 ≤ sSup (fullGaps L m) ∧
      sSup (fullGaps L m) ≤ sSup (meanGaps L m) ∧
      sSup (meanGaps L m) ≤ C/(m:ℝ)^2 := by
  obtain ⟨L,c,hL,hc,h⟩ := lower_rate
  refine ⟨L,c,2097152*π*L,hL,hc,by positivity,?_⟩
  intro m hm
  have upper : 2097152*π*L/(m:ℝ)^2 ∈ upperBounds (meanGaps L m) := by
    rintro _ ⟨P,f,g,hp,hu,hv,hf,hg,he,rfl⟩
    have hn : P.Nonempty := Finset.card_pos.mp (hp.symm ▸ hm)
    simpa only [hp] using (Scan.finite_recovery hf hg hL.le hu hv hn he).2
  have hb : BddAbove (meanGaps L m) := ⟨_,upper⟩
  obtain ⟨P,f,g,b,hp,hu,hv,hs,he,hh⟩ := h m hm
  have hm1 : |200-b| ∈ fullGaps L m := ⟨P,f,g,200,b,hp,hu,hv,hs,hh,rfl⟩
  have hm2 := full_sub L m hm1
  exact ⟨(he.trans (by linarith [neg_le_abs (200-b)] : b-200 ≤ |200-b|)).trans
    (le_csSup (hb.mono (full_sub L m)) hm1),
    csSup_le_csSup hb ⟨_,hm1⟩ (full_sub L m), csSup_le ⟨_,hm2⟩ (fun _ hr => upper hr)⟩

end Water.Precision
