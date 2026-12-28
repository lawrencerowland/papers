import Certificate.Terrain

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map Route
open Detours.Descent (Account)
namespace Landscape

variable {N : Ruler} {d b r e : ℝ} {f g : Plane → ℝ}

abbrev TerrainSet := Set (Plane → ℝ)
variable {F G : TerrainSet}

/-- A single walk is selected before choosing the terrain. -/
def Shared (N : Ruler) (F : TerrainSet) (b d : ℝ) :=
  ∃ T : Journey N P Q d, ∀ f ∈ F, Account (f ∘ T.go) 0 d b

def Possible (N : Ruler) (F : TerrainSet) (b : ℝ) : Set ℝ :=
  {d | ∃ f ∈ F, fitsR N f d b}

def Defensible (N : Ruler) (F : TerrainSet) (b r : ℝ) :=
  ∃ d, ∃ T : Journey N P Q d, ∀ f ∈ F,
    Account (f ∘ T.go) 0 d b ∧
    ∀ e, ∀ U : Journey N P Q e, Account (f ∘ U.go) 0 e b → d ≤ r*e

theorem split_choice :
    Defensible N F b r ↔
    ∃ d, Shared N F b d ∧ ∀ e ∈ Possible N F b, d ≤ r*e := by
  constructor
  · rintro ⟨d,T,h⟩
    refine ⟨d,⟨T,fun f hf => (h f hf).1⟩,?_⟩
    rintro e ⟨f,hf,U,hu⟩
    exact (h f hf).2 e U hu
  rintro ⟨d,⟨T,h⟩,hbest⟩
  exact ⟨d,T,fun f hf => ⟨h f hf,fun e U hu => hbest e ⟨f,hf,U,hu⟩⟩⟩

/-- A candidate is a duration and one path, rescaled to a common clock.
    'records' is the compact-path representation from the prices paper. -/
abbrev Candidate := ℝ × (ℝ → frame)

def admits (N : Ruler) (f : Plane → ℝ) (b : ℝ) : Set Candidate :=
  {z | ((z.1,b),z.2) ∈ records N f}

theorem closed_admits (hf : Continuous f) :
    IsClosed (admits N f b) :=
  (closed_records N hf).preimage
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

theorem shared_iff (hne : F.Nonempty) :
    Shared N F b d ↔ ∃ Z : ℝ → frame, ∀ f ∈ F, (d,Z) ∈ admits N f b := by
  obtain ⟨g,hg⟩ := hne
  constructor
  · rintro ⟨T,ht⟩
    have hd := (minimum N (show fitsR N g d b from ⟨T,ht g hg⟩)).1
    let Z (t : ℝ) : frame := ⟨T.go (d*t),T.inside _⟩
    refine ⟨Z,fun f h => ⟨hd,?_,?_,?_,T.bill.mpr (ht f h)⟩⟩
    · simp only [Z,mul_zero,T.start]
    · simp only [Z,mul_one,T.stop]
    intro s t
    exact (T.bound (d*s) (d*t)).trans_eq (by
      rw [← mul_sub,abs_mul,abs_of_nonneg T.nonneg])
  rintro ⟨Z,hZ⟩
  obtain ⟨hd,h0,h1,hs,_⟩ := hZ g hg
  change 2 ≤ d at hd
  have hp : 0 < d := by linarith
  let T : Journey N P Q d :=
    { go := fun t => (Z (t/d)).val
      nonneg := hp.le
      start := by rw [zero_div]; exact h0
      stop := by rw [div_self hp.ne']; exact h1
      inside := fun t => (Z _).property
      speed := by
        intro s t hst
        apply (hs (s/d) (t/d)).trans
        change d * |s/d-t/d| ≤ t-s
        rw [← sub_div,abs_div,abs_of_pos hp,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst),
          mul_div_cancel₀ _ hp.ne'] }
  refine ⟨T,fun f hf => T.bill.mp ?_⟩
  simp only [billedR,T,mul_div_cancel_left₀ _ hp.ne']
  exact (hZ f hf).2.2.2.2

theorem shared_closed (hne : F.Nonempty) (hc : ∀ f ∈ F, Continuous f) :
    IsClosed {d | Shared N F b d} := by
  haveI : CompactSpace frame := isCompact_iff_compactSpace.mp frame_compact
  have eq : {d | Shared N F b d} = Prod.fst '' (⋂ f ∈ F, admits N f b) := by
    ext d
    rw [mem_setOf_eq, shared_iff hne]
    constructor
    · rintro ⟨Z,hZ⟩
      exact ⟨(d,Z),by simpa only [mem_iInter] using hZ,rfl⟩
    rintro ⟨⟨e,Z⟩,hZ,rfl⟩
    exact ⟨Z,by simpa only [mem_iInter] using hZ⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_biInter fun f hf => closed_admits (hc f hf))

theorem possible_bound (N : Ruler) (F : TerrainSet) (b : ℝ) : BddBelow (Possible N F b) := by
  use 2
  rintro d ⟨_,_,hf⟩
  exact (minimum N hf).1

theorem shared_attained (hne : F.Nonempty) (hc : ∀ f ∈ F, Continuous f)
    (ok : ∃ d, Shared N F b d) :
    IsLeast {d | Shared N F b d} (sInf {d | Shared N F b d}) := by
  refine (shared_closed hne hc).isLeast_csInf ok ?_
  use 0
  rintro d ⟨T,_⟩
  exact T.nonneg

theorem criterion (hne : F.Nonempty) (hc : ∀ f ∈ F, Continuous f) (hr : 1 ≤ r) :
    Defensible N F b r ↔
      (∃ d, Shared N F b d) ∧ sInf {d | Shared N F b d} ≤ r * sInf (Possible N F b) := by
  rw [split_choice]
  have hp : 0 < r := zero_lt_one.trans_le hr
  constructor
  · rintro ⟨d,ok,h⟩
    obtain ⟨f,hf⟩ := hne
    obtain ⟨T,hT⟩ := ok
    have ex : ∃ t, Shared N F b t := ⟨d,T,hT⟩
    refine ⟨ex,(shared_attained ⟨f,hf⟩ hc ex).2 (show d ∈ {x | Shared N F b x} from ⟨T,hT⟩) |>.trans ?_⟩
    rw [mul_comm,← div_le_iff₀ hp]
    exact le_csInf ⟨d,f,hf,T,hT f hf⟩ fun e he =>
      (div_le_iff₀ hp).mpr (by rw [mul_comm];exact h e he)
  rintro ⟨ex,ineq⟩
  exact ⟨_,(shared_attained hne hc ex).1,fun _ he =>
    ineq.trans (mul_le_mul_of_nonneg_left (csInf_le (possible_bound N F b) he) hp.le)⟩

end Landscape
