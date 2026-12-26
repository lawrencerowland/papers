import Water.Chord
import Water.Resolution

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

/-! The finite survey theorem. D may contain any nonzero vectors.
The last equivalence uses the chart (-p,1) to distinguish directions. -/

theorem vertical {f : Plane → ℝ} (hf : Continuous f) {x : ℝ} (hx : x ∈ strip)
    {E : Set ℝ} (hE : MeasurableSet E) :
    chordLaw f Complex.I (x:ℂ) E = mass (column f x) E (-2) 2 := by
  have hs : lineAt Complex.I (x:ℂ) ⁻¹' box = strip := by
    ext y
    simp [xy_box,lineAt,hx]
  have he : profile3D f ∘ lineAt Complex.I (x:ℂ) = column f x := by
    funext y
    simp [profile3D,lineAt,xy,column]
  rw [chordLaw,hs,he,Measure.map_apply (col_cont hf x).measurable hE,
    Measure.restrict_apply ((col_cont hf x).measurable hE),inter_comm]
  rfl

theorem columns {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ p, chordLaw f Complex.I p = chordLaw g Complex.I p) : Columns f g := by
  intro x hx E hE
  rw [← vertical hf hx hE,← vertical hg hx hE,he]

def Shared (f g : Plane → ℝ) (a b : ℝ) :=
  Admissible f ∧ Admissible g ∧ bestPass f = a ∧ bestPass g = b ∧
  a ∈ floors f ∧ b ∈ floors g ∧ Budgets f a ∧ Budgets g b ∧
  Measure.map f ground = Measure.map g ground ∧ Columns f g ∧
  ∃ k : ℝ, 0 < k ∧ SameImages box 800 k (profile3D f) (profile3D g)

theorem Grade.reached {B : Board} (G : Grade B) (k : Bool) :
    G.floorLine k ∈ floors (G.mountain k) := by
  obtain ⟨X,Y,hw,h⟩ := G.hike k
  refine ⟨X,Y,hw,fun t ht => ?_⟩
  rw [h t ht,← G.along_b k]
  exact G.along_min k ht

theorem finite_survey (D : Finset ℂ) (hd : ∀ d ∈ D, d ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 800) :
    ∃ f g, Shared f g a b ∧ ∀ d ∈ D, ∀ p, chordLaw f d p = chordLaw g d p := by
  obtain ⟨B,hB⟩ := board_exists (insert Complex.I D) (by
    intro d h
    rcases Finset.mem_insert.mp h with rfl|hm
    · exact Complex.I_ne_zero
    exact hd d hm)
  obtain ⟨G,he,he'⟩ := B.grades ha hab hb
  have h0 : G.floorLine false = a := by simpa [Grade.floorLine]
  have h1 : G.floorLine true = b := he'
  have hf := G.mountain_ok false
  have hg := G.mountain_ok true
  have hc := columns hf.smooth.continuous hg.smooth.continuous
    (G.chord (hB _ (Finset.mem_insert_self ..)))
  refine ⟨G.mountain false,G.mountain true,?_,fun d h =>
    G.chord (hB d (Finset.mem_insert_of_mem h))⟩
  rw [← h0,← h1]
  exact ⟨hf,hg,G.pass false,G.pass true,G.reached false,G.reached true,G.descent false,
    G.descent true,hc.law hf.smooth.continuous hg.smooth.continuous,hc,G.gap,G.gap_pos,G.images⟩

def direction (p : ℝ) : ℂ := ⟨-p,1⟩

theorem chart (f : Plane → ℝ) (p b : ℝ) :
    chordLaw f (direction p) (b:ℂ) = Scan.traceLaw f p b := by
  have he : xy ∘ lineAt (direction p) (b:ℂ) = Scan.point p b := by
    funext t
    simp [xy,lineAt,Scan.point,direction]
    ring
  have hs : lineAt (direction p) (b:ℂ) ⁻¹' box = Scan.sectionAt p b := by
    rw [Scan.sectionAt,← he]
    rfl
  rw [chordLaw,hs,Scan.traceLaw,← he]
  rfl

/-- The exact dividing line. With finitely many directions even the
whole height histograms leave any prescribed pair of answers possible
for suitable common data. Infinitely many directions need only means. -/
theorem threshold (D : Set ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 800) :
    (∃ f g, Shared f g a b ∧ ∀ p ∈ D, ∀ c, Scan.traceLaw f p c = Scan.traceLaw g p c) ↔
    D.Finite := by
  constructor
  · rintro ⟨f,g,⟨hf,hg,h1,h2,_⟩,h⟩
    by_contra hi
    have he := Scan.pass_fixed hf hg hi fun p hp c =>
      Scan.from_law hf.smooth.continuous hg.smooth.continuous (h p hp c)
    exact hab.ne (h1.symm.trans (he.trans h2))
  intro hd
  let S := (hd.image direction).toFinset
  have hn (d : ℂ) (h : d ∈ S) : d ≠ 0 := by
    obtain ⟨p,_,rfl⟩ := (hd.image direction).mem_toFinset.mp h
    exact fun he => one_ne_zero (show (1:ℝ) = 0 from congrArg Complex.im he)
  obtain ⟨f,g,hfg,h⟩ := finite_survey S hn ha hab hb
  refine ⟨f,g,hfg,?_⟩
  intro p hp c
  rw [← chart f,← chart g]
  exact h _ ((hd.image direction).mem_toFinset.mpr ⟨p,hp,rfl⟩) _

end Water.Trade
