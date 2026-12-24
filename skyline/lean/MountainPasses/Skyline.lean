import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter Topology
open scoped Real ContDiff

namespace MountainPasses.Skyline


/-! A side view of a height graph. The first coordinate is horizontal in the
image and the second is depth. This file is independent of the pass theorems. -/

abbrev Terrain := ℝ → ℝ → ℝ

def outline (h : Terrain) (D : Set ℝ) (x : ℝ) := sSup (h x '' D)

def fill (h : Terrain) (D : Set ℝ) (y : ℝ → ℝ) (x : ℝ) :=
  outline h D x - h x (y x)

def grade (g : ℝ → ℝ) (a b : ℝ) := (g b - g a) / (b-a)

def angle (slope : ℝ) := Real.arctan slope

variable {D : Set ℝ} {h : Terrain} {x z a b : ℝ}

/-- Projecting all ground at or below the height graph gives precisely a
subgraph bounded above by the outline, including the top boundary. -/
theorem top (hc : IsCompact D) (hn : D.Nonempty) (hh : ContinuousOn (h x) D) :
    IsGreatest (h x '' D) (outline h D x) := by
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn hn hh
  have ht : IsGreatest (h x '' D) (h x y) := by
    refine ⟨⟨y,hy,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hm ht
  unfold outline
  rwa [ht.csSup_eq]

theorem projection (hc : IsCompact D) (hn : D.Nonempty) (hh : ContinuousOn (h x) D) :
    (∃ y ∈ D, z ≤ h x y) ↔ z ≤ outline h D x := by
  have ht := top hc hn hh
  constructor
  · rintro ⟨y,hy,hz⟩
    exact hz.trans (ht.2 (mem_image_of_mem _ hy))
  · intro hz
    obtain ⟨y,hy,he⟩ := ht.1
    exact ⟨y,hy,he.symm ▸ hz⟩

theorem fill_nonneg (hc : IsCompact D) (hn : D.Nonempty) (hh : ContinuousOn (h x) D)
    {y : ℝ → ℝ} (hy : y x ∈ D) : 0 ≤ fill h D y x :=
  sub_nonneg.mpr ((top hc hn hh).2 (mem_image_of_mem _ hy))

/-- Even where the foremost visible source changes, the secant slope is
sandwiched between the secants of the two endpoint winners. -/
theorem secant_bounds (ha : IsGreatest (h a '' D) (outline h D a))
    (hb : IsGreatest (h b '' D) (outline h D b)) (hab : a < b)
    {u v : ℝ} (hu : u ∈ D) (hv : v ∈ D)
    (heu : h a u = outline h D a) (hev : h b v = outline h D b) :
    grade (fun t => h t u) a b ≤ grade (outline h D) a b ∧
    grade (outline h D) a b ≤ grade (fun t => h t v) a b := by
  unfold grade
  exact ⟨div_le_div_of_nonneg_right
    (sub_le_sub (hb.2 (mem_image_of_mem _ hu)) heu.ge) (sub_nonneg.mpr hab.le),
    div_le_div_of_nonneg_right
      (sub_le_sub hev.ge (ha.2 (mem_image_of_mem _ hv))) (sub_nonneg.mpr hab.le)⟩

/-- Finite differences require no differentiability. L denotes horizontal
map length and may include any amount of lateral travel. -/
theorem finite_fill (h : Terrain) (D : Set ℝ) (y : ℝ → ℝ) {L : ℝ}
    (hab : a < b) (hl : 0 < L) :
    grade (outline h D) a b =
      L / (b-a) * ((h b (y b) - h a (y a)) / L) + grade (fill h D y) a b := by
  have hp := sub_pos.mpr hab
  unfold grade fill
  field_simp
  ring

/-- At a differentiability point every active profile has the same derivative
as the outline, provided the profile is itself differentiable there. -/
theorem active_derivative {p q u : ℝ} (hd : HasDerivAt (outline h D) p x)
    (hu : HasDerivAt (fun t => h t u) q x)
    (he : h x u = outline h D x) (hle : ∀ᶠ t in 𝓝 x, h t u ≤ outline h D t) :
    p = q := by
  have hm : IsLocalMin (fun t => outline h D t - h t u) x := by
    filter_upwards [hle] with t ht
    change outline h D x - h x u ≤ outline h D t - h t u
    rw [he,sub_self]
    exact sub_nonneg.mpr ht
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hd.sub hu))

/-- Components of the total derivative of a real height field. -/
def cross (A : (ℝ × ℝ) →L[ℝ] ℝ) := A (1,0)
def depth (A : (ℝ × ℝ) →L[ℝ] ℝ) := A (0,1)
def speed (v : ℝ) := √(1 + v^2)
def walkGrade (A : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ) := (cross A + depth A * v) / speed v

theorem speed_pos (v : ℝ) : 0 < speed v := by unfold speed; positivity

theorem route_derivative {A : (ℝ × ℝ) →L[ℝ] ℝ} {y : ℝ → ℝ} {v : ℝ}
    (hy : HasDerivAt y v x) (hh : HasFDerivAt (Function.uncurry h) A (x,y x)) :
    HasDerivAt (fun t => h t (y t)) (cross A + depth A * v) x := by
  have e : A (1,v) = cross A + depth A * v := by
    rw [show ((1,v) : ℝ × ℝ) = (1,0) + v • ((0,1) : ℝ × ℝ) by ext <;> simp,
      map_add,map_smul,smul_eq_mul,mul_comm v]
    rfl
  rw [← e]
  exact hh.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk hy)

/-- Differential form of the viewing equation, with signed angles in radians. -/
theorem differential_fill {A : (ℝ × ℝ) →L[ℝ] ℝ} {y : ℝ → ℝ} {p v : ℝ}
    (hs : HasDerivAt (outline h D) p x)
    (hy : HasDerivAt y v x) (hh : HasFDerivAt (Function.uncurry h) A (x,y x)) :
    Real.tan (angle p) =
      speed v * Real.tan (angle (walkGrade A v)) + deriv (fill h D y) x := by
  have hd : HasDerivAt (fill h D y) (p - (cross A + depth A * v)) x :=
    hs.sub (route_derivative hy hh)
  rw [hd.deriv,angle,angle,Real.tan_arctan,Real.tan_arctan,walkGrade,
    mul_div_cancel₀ _ (speed_pos v).ne']
  ring

/-- Weak minimax for signed grades of a finite list of routes and sections.
This statement does not identify the skyline with a maximum of grades. -/
theorem weak_minimax {I J : Type*} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (g : I → J → ℝ) : (⨆ i, ⨅ j, g i j) ≤ ⨅ j, ⨆ i, g i j := by
  apply ciSup_le
  intro i
  apply le_ciInf
  intro j
  exact (ciInf_le (finite_range (g i)).bddBelow j).trans
    (le_ciSup (finite_range (fun k => g k j)).bddAbove i)

/-- Angular skyline along one bearing for an eye at height H. The profile p
is height as a function of horizontal range along that bearing. -/
def raySlope (p : ℝ → ℝ) (H r : ℝ) := (p r - H) / r

theorem perspective {p : ℝ → ℝ} (H : ℝ) (hc : IsCompact D) (hn : D.Nonempty)
    (hp : ContinuousOn p D) (hD : ∀ r ∈ D, 0 < r) :
    IsGreatest ((fun r => Real.arctan ((p r - H) / r)) '' D)
      (Real.arctan (sSup (raySlope p H '' D))) := by
  have hs : ContinuousOn (raySlope p H) D :=
    (hp.sub continuousOn_const).div continuousOn_id (fun r hr => (hD r hr).ne')
  have ht := top (h := fun _ => raySlope p H) (x := 0) hc hn hs
  have hm : IsGreatest (raySlope p H '' D) (sSup (raySlope p H '' D)) := ht
  have ha := Real.arctan_mono.map_isGreatest hm
  rw [image_image] at ha
  exact ha

/-- For an observer at the origin of horizontal coordinates, the bearing
profile is obtained by restriction to the corresponding half-line. -/
theorem bearing (f : ℝ × ℝ → ℝ) (hf : Continuous f) (H φ : ℝ)
    (hc : IsCompact D) (hn : D.Nonempty) (hD : ∀ r ∈ D, 0 < r) :
    let p := fun r : ℝ => f (r * Real.cos φ,r * Real.sin φ)
    IsGreatest ((fun r => Real.arctan ((p r - H) / r)) '' D)
      (Real.arctan (sSup (raySlope p H '' D))) := by
  intro p
  exact perspective H hc hn (show Continuous p by unfold p; fun_prop).continuousOn hD

/-- Any continuous walk between two image columns crosses each intervening
column. Hence a lower bound along the walk is bounded by the apparent col,
even if the walk backtracks. -/
theorem pass_obstruction {X Y : ℝ → ℝ} {m : ℝ}
    (hc : IsCompact D) (hn : D.Nonempty) (hh : ∀ t, ContinuousOn (h t) D)
    (hx : ContinuousOn X (Icc 0 1)) (hy : ∀ t ∈ Icc (0:ℝ) 1, Y t ∈ D)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m ≤ h (X t) (Y t)) :
    ∀ u ∈ Icc (X 0) (X 1), m ≤ outline h D u := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc zero_le_one hx hu
  exact (projection hc hn (hh _)).mp ⟨Y t,hy t ht,hm t ht⟩

end MountainPasses.Skyline
