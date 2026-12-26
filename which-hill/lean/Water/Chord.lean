import Water.Face

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Trade
open Paired Paired.Sard Paired.Layout
open Spiral Wrap

/-! A chord survey keeps the entire height distribution on *each*
line. The parameter below measures length in multiples of ‖d‖. -/

def lineAt (d p : ℂ) (t : ℝ) := p + (t:ℂ)*d
def chordLaw (f : Plane → ℝ) (d p : ℂ) :=
  (volume.restrict (lineAt d p ⁻¹' box)).map (profile3D f ∘ lineAt d p)

theorem line_cont (d p : ℂ) : Continuous (lineAt d p) := by unfold lineAt;fun_prop

namespace Board
variable (B : Board) {d v w : ℂ}

def slice (d p v : ℂ) := {t | B.patch v (B.azimuth (lineAt d p t))}
def tiles (d p : ℂ) := ⋃ v ∈ B.A, B.slice d p v

theorem meas_slice (d p v : ℂ) : MeasurableSet (B.slice d p v) := by
  have hc : Continuous (fun t => ‖B.azimuth (lineAt d p t)-B.site v‖) := by
    have h := line_cont d p
    unfold azimuth;fun_prop
  exact measurableSet_lt hc.measurable measurable_const

theorem meas_tiles (d p : ℂ) : MeasurableSet (B.tiles d p) :=
  MeasurableSet.biUnion B.A.countable_toSet fun v _ => B.meas_slice d p v

theorem slide (p : ℂ) {s : ℝ} (h : w = v+(s:ℂ)*(cis B.θ*d)) (t : ℝ) :
    B.azimuth (lineAt d p (t+s))-B.site w =
    B.azimuth (lineAt d p t)-B.site v := by
  rw [h]
  simp only [azimuth,site,lineAt,Complex.ofReal_add]
  ring

end Board

namespace Grade

variable {B : Board} (G : Grade B) {v w d : ℂ}

def portion (k : Bool) (d p : ℂ) (E : Set ℝ) (v : ℂ) :=
  B.slice d p v ∩ (G.face k ∘ lineAt d p) ⁻¹' E

theorem face_cont (k : Bool) (d p : ℂ) : Continuous (G.face k ∘ lineAt d p) :=
  ((G.mountain_ok k).smooth.continuous.comp xy.continuous).comp (line_cont d p)

theorem separate (k : Bool) (d p : ℂ) (E : Set ℝ) :
    (B.A : Set ℂ).PairwiseDisjoint (G.portion k d p E) := by
  intro v hv w hw he
  exact disjoint_left.mpr fun _ h1 h2 => he (B.patch_unique hv hw h1.1 h2.1)

theorem meas_portion (k : Bool) (d p : ℂ) {E : Set ℝ} (hE : MeasurableSet E) (v : ℂ) :
    MeasurableSet (G.portion k d p E v) :=
  (B.meas_slice d p v).inter ((G.face_cont k d p).measurable hE)

theorem translate (p : ℂ) (E : Set ℝ) (hv : v ∈ B.A) (hw : w ∈ B.A)
    (hc : B.colour w = !B.colour v) {s : ℝ} (h : w = v+(s:ℂ)*(cis B.θ*d)) :
    volume (G.portion false d p E v) = volume (G.portion true d p E w) := by
  rw [← measure_preimage_add_right volume s (G.portion true d p E w)]
  apply congrArg volume
  ext t
  have he := B.slide p h t
  have hu : t+s ∈ B.slice d p w ↔ t ∈ B.slice d p v := by
    change ‖B.azimuth (lineAt d p (t+s))-B.site w‖ < B.r ↔ _
    rw [he]
    rfl
  change (_ ∧ G.face false (lineAt d p t) ∈ E) ↔
    ((t+s ∈ B.slice d p w) ∧ G.face true (lineAt d p (t+s)) ∈ E)
  rw [hu]
  exact and_congr_right fun hh => by rw [G.matching hv hw hc he hh]

theorem split (k : Bool) (d p : ℂ) {E : Set ℝ} (hE : MeasurableSet E) :
    chordLaw (G.mountain k) d p E = (∑ v ∈ B.A, volume (G.portion k d p E v)) +
      volume (((G.face k ∘ lineAt d p) ⁻¹' E ∩ lineAt d p ⁻¹' box) \ B.tiles d p) := by
  have hf : Measurable (profile3D (G.mountain k) ∘ lineAt d p) := (G.face_cont k d p).measurable
  rw [chordLaw,Measure.map_apply hf hE,Measure.restrict_apply (hf hE),
    ← measure_inter_add_diff _ (B.meas_tiles d p),
    ← measure_biUnion_finset (G.separate k d p E) (fun v _ => G.meas_portion k d p hE v)]
  congr 2
  ext t
  change ((G.face k (lineAt d p t) ∈ E ∧ lineAt d p t ∈ box) ∧ t ∈ B.tiles d p) ↔ _
  simp only [Board.tiles,mem_iUnion,portion,mem_inter_iff,mem_preimage,Function.comp_apply]
  constructor
  · rintro ⟨⟨he,_⟩,v,hv,h⟩
    exact ⟨v,hv,h,he⟩
  rintro ⟨v,hv,h,he⟩
  exact ⟨⟨he,inner_sub (B.actual_inside hv h)⟩,v,hv,h⟩

theorem chord (hd : Matches B.A B.colour (cis B.θ*d)) (p : ℂ) :
    chordLaw (G.mountain false) d p = chordLaw (G.mountain true) d p := by
  obtain ⟨σ,hσ⟩ := hd
  ext E hE
  rw [G.split false d p hE,G.split true d p hE]
  apply congrArg₂ (·+·)
  · refine Finset.sum_bij' (fun v _ => σ v) (fun v _ => σ v) (fun v hv => (hσ v hv).1)
      (fun v hv => (hσ v hv).1) (fun v hv => (hσ v hv).2.1) (fun v hv => (hσ v hv).2.1) ?_
    intro v hv
    obtain ⟨hw,_,hc,s,hs⟩ := hσ v hv
    exact G.translate p E hv hw hc hs
  apply congrArg volume
  ext t
  simp only [mem_diff,mem_inter_iff,mem_preimage,Function.comp_apply]
  by_cases h : t ∈ B.tiles d p
  · simp [h]
  have he : ∀ v ∈ B.A, ¬B.patch v (B.azimuth (lineAt d p t)) :=
    fun v hv hp => h (mem_iUnion₂.mpr ⟨v,hv,hp⟩)
  rw [G.common he]

end Grade
end Water.Trade
