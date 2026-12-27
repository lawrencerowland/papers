import Climb.Ruler
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

structure Journey (N : Ruler) (p q : Plane) (d : ℝ) where
  go : ℝ → Plane
  nonneg : 0 ≤ d
  start : go 0 = p
  stop : go d = q
  inside : ∀ t : ℝ, go t ∈ frame
  speed : ∀ s t : ℝ, s ≤ t → N.step (go s) (go t) ≤ t-s

def legible (N : Ruler) (f : Plane → ℝ) (p q : Plane) (d b : ℝ) :=
  ∃ T : Journey N p q d, Account (f ∘ T.go) 0 d b

def fitsR (N : Ruler) (f : Plane → ℝ) (d b : ℝ) := legible N f P Q d b

def bestR (N : Ruler) (f : Plane → ℝ) (l d b : ℝ) :=
  fitsR N f d b ∧ ∀ e c, fitsR N f e c → d + l*b ≤ e + l*c

def shortestR (N : Ruler) (f : Plane → ℝ) (b d : ℝ) :=
  fitsR N f d b ∧ ∀ e, fitsR N f e b → d ≤ e

def billedR (f : Plane → ℝ) (T : Journey N P Q d) (b : ℝ) :=
  Within (fun t => f (T.go (d * Down.clock t))) b

def winsR (f : Plane → ℝ) (l : ℝ) (T : Journey N P Q d) (b : ℝ) :=
  billedR f T b ∧ bestR N f l d b

def shareR (N : Ruler) (f g : Plane → ℝ) :=
  ∀ l : ℝ, 0 < l → ∀ d : ℝ, ∀ T : Journey N P Q d, ∀ b : ℝ,
    (winsR f l T b ↔ winsR g l T b) ∧
    (winsR f l T b → ∀ t ∈ Icc (0:ℝ) d, f (T.go t) = g (T.go t))

theorem Journey.bound (T : Journey N p q d) (s t) : N.step (T.go s) (T.go t) ≤ |s-t| := by
  rcases le_total s t with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact T.speed s t h
  rw [N.step_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact T.speed t s h

def Journey.slow (T : Journey N P Q d) : Trip frame P Q (2*d) where
  go t := T.go (t/2)
  nonneg := by linarith [T.nonneg]
  start := by rw [zero_div,T.start]
  stop := by rw [show 2*d/2 = d by ring,T.stop]
  inside t := T.inside _
  speed s t h := (N.le_step _ _).trans (by
    linarith [T.speed (s/2) (t/2) (by linarith)])

theorem Journey.equiv (T : Journey N P Q d) :
    billedR f T b ↔ billed f T.slow b := by
  simp only [billedR,billed,Journey.slow,show ∀ t : ℝ, 2*d*t/2 = d*t from fun _ => by ring]

theorem Journey.bill (T : Journey N P Q d) :
    billedR f T b ↔ Account (f ∘ T.go) 0 d b := by
  rw [T.equiv,account]
  constructor
  · intro h
    have hu : MapsTo (fun x : ℝ => 2*x) (Icc 0 d) (Icc 0 (2*d)) := by
      intro x hx
      simp only [mem_Icc]
      constructor <;> linarith [hx.1,hx.2]
    have hv := h.pull T.nonneg hu (by intro x _ y _ hxy;dsimp;linarith)
    simpa only [Function.comp_def,Journey.slow,show ∀ x : ℝ, 2*x/2 = x from fun _ => by ring] using hv
  intro h
  have hu : MapsTo (fun x : ℝ => x/2) (Icc 0 (2*d)) (Icc 0 d) := by
    intro x hx
    simp only [mem_Icc]
    constructor <;> linarith [hx.1,hx.2]
  exact h.pull T.slow.nonneg hu (by intro x _ y _ hxy;dsimp;linarith)

theorem from_road (N : Ruler) (h : Can f p q d b) : legible N f p q d b := by
  obtain ⟨T,hT⟩ := h
  exact ⟨⟨T.go,T.nonneg,T.start,T.stop,fun t => (T.inside t).1,
    fun s t hs => (N.step_le ..).trans (T.speed _ _ hs)⟩,hT⟩

theorem from_coord (N : Ruler) (h : fits f d b) : fitsR N f d b :=
  from_road N (fits_iff.mp h)
theorem to_coord (h : fitsR N f d b) : fits f (2*d) b := by
  obtain ⟨T,hT⟩ := h
  exact ⟨T.slow,T.equiv.mp (T.bill.mpr hT)⟩
theorem minimum (N : Ruler) (h : fitsR N f d b) : 2 ≤ d ∧ 0 ≤ b :=
  ⟨by linarith [len_min (to_coord h)],(Price.nonneg (to_coord h)).2⟩

theorem legible.bigger (h : legible N f p q d b) (hc : b ≤ c) : legible N f p q d c := by
  obtain ⟨T,hT⟩ := h
  exact ⟨T,hT.bigger hc⟩

end Climb.Map
