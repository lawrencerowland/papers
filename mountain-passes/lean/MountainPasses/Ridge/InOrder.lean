import MountainPasses.Ridge.Walking

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {p : Fin n → ℝ}

variable {w : ℝ → ℝ} {t : ℝ} {m : Plan w b}
variable {u : Fin (n+1) → ℝ → ℝ}
open Knot

variable {A : Set ℂ} {B : Finset (Fin (n+1))}

variable {s : Mark n → ℂ}

/-- A complete specification in the in-order indexing of Section 9.
There are n internal vertices and n+1 named leaves. -/
structure Realises (w : ℝ → ℝ) (p : Fin n → ℝ) (s : Mark n → ℂ)
    (u : Fin (n+1) → ℝ → ℝ) (f : ℂ → ℝ) : Prop where
  values : MapsTo f disc (Icc 0 1)
  c1 : ContDiff ℝ 1 f
  regular : Regular w f
  smooth : ∀ z, (∀ j, z ≠ s (.inr j)) → ContDiffAt ℝ ∞ f z
  collar : ∃ r : ℝ, r < 1 ∧ ∀ z : ℂ, r ≤ ‖z‖ → f z = 1-‖z‖^2
  critical : ∀ z, fderiv ℝ f z = 0 ↔ ∃ v, z = s v
  summit : ∀ i, SummitAt f (s (.inl i))
  maxima : ∀ z, IsLocalMax f z ↔ ∃ i, z = s (.inl i)
  saddle : ∀ j, f (s (.inr j)) = p j ∧ SaddleAt f (s (.inr j)) (p j)
  contact : ∀ j : Fin n,
    s (.inr j) ∈ connectedComponentIn (MountainPasses.high f (p j)) (s (.inl j.castSucc)) ∧
    s (.inr j) ∈ connectedComponentIn (MountainPasses.high f (p j)) (s (.inl j.succ))
  paths : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ MountainPasses.high f t,
    IsPathConnected (connectedComponentIn (MountainPasses.high f t) z) ∧
    ∃ i, s (.inl i) ∈ connectedComponentIn (MountainPasses.high f t) z
  joined : ∀ t ∈ Icc (0:ℝ) 1, ∀ i j,
    s (.inl j) ∈ connectedComponentIn (MountainPasses.high f t) (s (.inl i)) ↔ together p t i j
  walk : ∀ i l, i ≠ l → ∃ t, IsLeast (p '' between i l) t ∧
    IsGreatest (minima f (s (.inl i)) (s (.inl l))) t ∧
    InteriorPass f (s (.inl i)) (s (.inl l)) t
  distribution : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ MountainPasses.high f t,
    let C := connectedComponentIn (MountainPasses.high f t) z
    (area.restrict C).map f = branchLaw u t (leaves s C)
  uniform : law f = volume.restrict (Icc (0:ℝ) 1)

theorem Assembly.realises (d : Assembly w b s u) (hs : Sites s) (hp : p ∈ chamber b) :
    Realises w p s u (d.land p) where
  values _ := d.range hp
  c1 := d.c1 hp
  regular := d.regular hp
  smooth _ := d.smooth hp
  collar := d.collar hp
  critical := d.critical hp
  summit := d.summit hp
  maxima := d.maxima hp
  saddle j := ⟨d.saddle hp j,d.saddle_chart hp j⟩
  contact := d.contact hp
  paths _ ht _ := d.paths hp ht
  joined _ ht := d.read_cut hp ht
  walk _ _ := d.walk hp hs
  distribution _ ht _ := d.equation_one hp ht
  uniform := d.uniform hp

def compress (p : Fin n → ℝ) (j : Fin n) := (1+p j)/3

theorem compress_frame (hr : ∀ j, p j ∈ Ioo (0:ℝ) 1) (hi : Function.Injective p) :
    Frame (compress p) := by
  constructor
  · intro j
    unfold compress
    exact ⟨by linarith [(hr j).1],by linarith [(hr j).2]⟩
  intro j k he
  apply hi
  unfold compress at he
  linarith

theorem compress_chamber (p : Fin n → ℝ) : chamber (compress p) = chamber p := by
  have h (i j) : compress p i < compress p j ↔ p i < p j := by
    unfold compress
    constructor <;> intro h <;> linarith
  simp only [chamber,h]

/-- Theorem 2, with all vertices in in-order positions. A single family
is defined on the entire open chamber. Its value is an ambient extension
whose restriction to the closed disc has the specified law. -/
theorem in_order (hw : Modulus w) (hf : osgood w ≠ ⊤) (hs : Sites s) (hu : Shares u)
    (hr : ∀ j, p j ∈ Ioo (0:ℝ) 1) (hi : Function.Injective p) :
    ∃ F : (Fin n → ℝ) → ℂ → ℝ,
      Varies w (chamber p) F ∧ ∀ q ∈ chamber p, Realises w q s u (F q) := by
  obtain ⟨d⟩ := assemble hw hf (compress_frame hr hi) hs hu
  rw [← compress_chamber p]
  exact ⟨d.land,d.varies,fun _ => d.realises hs⟩

theorem prescribed (hw : Modulus w) (hf : osgood w ≠ ⊤) (hs : Sites s) (hu : Shares u)
    (hr : ∀ j, p j ∈ Ioo (0:ℝ) 1) (hi : Function.Injective p) :
    ∃ f : ℂ → ℝ, Realises w p s u f := by
  obtain ⟨F,_,h⟩ := in_order hw hf hs hu hr hi
  exact ⟨F p,h p ⟨hr,fun _ _ h => h⟩⟩

end MountainPasses.Ridge
