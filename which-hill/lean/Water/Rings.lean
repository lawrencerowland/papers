import Water.Columns
import Water.Shield

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Wrap
open Paired Paired.Sard Paired.Layout

/-! The two rotations are supported in disjoint annuli away from
both summits and the boundary. The changed rows lie in the cores. -/

open Spiral

abbrev xy := Complex.equivRealProdCLM
def box : Set ℂ := xy ⁻¹' frame
def axle (h : ℝ) : ℂ := ⟨0,h⟩
def band (h : ℝ) : Spiral.Ring := ⟨axle h,69/200,7/20,by norm_num,by norm_num⟩
def rangeCentre := Icc (2/5:ℝ) (8/5)

variable {x y h : ℝ} {z : ℂ}
@[simp] theorem axle_re (h : ℝ) : (axle h).re = 0 := rfl
@[simp] theorem axle_im (h : ℝ) : (axle h).im = h := rfl
@[simp] theorem band_c (h : ℝ) : (band h).c = axle h := rfl
@[simp] theorem band_p (h : ℝ) : (band h).p = 69/200 := rfl
@[simp] theorem band_q (h : ℝ) : (band h).q = 7/20 := rfl

theorem xy_box : z ∈ box ↔ z.re ∈ strip ∧ z.im ∈ strip := by
  rw [box,mem_preimage,← square_eq]
  rfl

theorem abs_coordinate (z : ℂ) (h : ℝ) :
    |z.re| ≤ ‖z-axle h‖ ∧ |z.im-h| ≤ ‖z-axle h‖ := by
  exact ⟨by simpa using Complex.abs_re_le_norm (z-axle h),
    by simpa using Complex.abs_im_le_norm (z-axle h)⟩

theorem band_inside (hh : h ∈ rangeCentre) (hz : ‖z-axle h‖ ≤ 7/20) :
    xy z ∈ Paired.Sard.inner := by
  have hx := abs_le.mp ((abs_coordinate z h).1.trans hz)
  have hy := abs_le.mp ((abs_coordinate z h).2.trans hz)
  change (2/5:ℝ) ≤ h ∧ h ≤ 8/5 at hh
  change z.re ∈ Ioo (-2:ℝ) 2 ∧ z.im ∈ Ioo (-2:ℝ) 2
  constructor <;> constructor <;> linarith

theorem band_box (hh : h ∈ rangeCentre) (z : ℂ) (hz : ‖z-(band h).c‖ ≤ (band h).q) :
    z ∈ box := inner_sub (band_inside hh hz)

theorem small_radius (hx : |x| < 1/16) (hy : |y-h| ≤ 11/40) :
    ‖xy.symm (x,y) - axle h‖ < 69/200 := by
  have hu : x^2 < (1/16:ℝ)^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have hv : (y-h)^2 ≤ (11/40:ℝ)^2 := by nlinarith [sq_abs (y-h),abs_nonneg (y-h)]
  have he : ‖xy.symm (x,y) - axle h‖^2 = x^2 + (y-h)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [xy]
    ring
  nlinarith [norm_nonneg (xy.symm (x,y) - axle h)]

def atBand (h : ℝ) : Plane ≃ₜ Plane :=
  (xy.symm.toHomeomorph.trans (band h).homeo).trans xy.toHomeomorph

theorem atBand_eq (p : Plane) : atBand h p = xy ((band h).turn (xy.symm p)) := rfl
theorem atBand_fix {p : Plane} (hf : (band h).turn (xy.symm p) = xy.symm p) :
    atBand h p = p := by rw [atBand_eq,hf,xy.apply_symm_apply]

theorem atBand_moves (hh : h ∈ rangeCentre) (p : Plane) :
    atBand h p = p ∨ (p ∈ Paired.Sard.inner ∧ atBand h p ∈ Paired.Sard.inner) := by
  by_cases ht : (band h).turn (xy.symm p) = xy.symm p
  · exact Or.inl (atBand_fix ht)
  obtain ⟨_,hq⟩ := (band h).open_annulus ht
  right
  have he := band_inside hh (z := xy.symm p) hq.le
  rw [xy.apply_symm_apply] at he
  refine ⟨he,band_inside hh ?_⟩
  exact ((band h).turn_circ _).trans_le hq.le

theorem atBand_far (hx : 7/20 ≤ |x|) (y : ℝ) : atBand h (x,y) = (x,y) := by
  apply atBand_fix
  apply (band h).outer
  exact hx.trans (by simpa [xy] using (abs_coordinate (xy.symm (x,y)) h).1)

def rotate (hh : h ∈ rangeCentre) : Warp where
  map := atBand h
  smooth := xy.contDiff.comp ((band h).smooth.comp xy.symm.contDiff)
  backward := xy.contDiff.comp ((band h).smooth_undo.comp xy.symm.contDiff)
  square := by
    intro p
    rcases atBand_moves hh p with he|⟨ha,hb⟩
    · rw [he]
    exact iff_of_true (inner_sub hb) (inner_sub ha)
  inside := by
    intro p
    rcases atBand_moves hh p with he|⟨ha,hb⟩
    · rw [he]
    exact iff_of_true hb ha
  left := atBand_far (by norm_num) _
  right := atBand_far (by norm_num) _

theorem lo : (2/5:ℝ) ∈ rangeCentre := by norm_num [rangeCentre]
theorem up : (8/5:ℝ) ∈ rangeCentre := by norm_num [rangeCentre]
def twist : Warp := (rotate lo).thenMap (rotate up)

theorem low_clear (hl : ‖z-axle (2/5)‖ ≤ 7/20) :
    7/20 ≤ ‖z-axle (8/5)‖ := by
  have he := (abs_coordinate z (2/5)).2.trans hl
  linarith [(abs_le.mp he).2,neg_le_abs (z.im-8/5),(abs_coordinate z (8/5)).2]

theorem high_clear (hl : ‖z-axle (8/5)‖ ≤ 7/20) :
    7/20 ≤ ‖z-axle (2/5)‖ := by
  have he := (abs_coordinate z (8/5)).2.trans hl
  linarith [(abs_le.mp he).1,le_abs_self (z.im-2/5),(abs_coordinate z (2/5)).2]

theorem twist_eq (z : ℂ) :
    twist.map (xy z) = xy ((band (8/5)).turn ((band (2/5)).turn z)) := by
  change atBand (8/5) (atBand (2/5) (xy z)) = _
  rw [atBand_eq,atBand_eq,xy.symm_apply_apply,xy.symm_apply_apply]

theorem lower_turn (hl : ‖z-axle (2/5)‖ ≤ 7/20) :
    twist.map (xy z) = xy ((band (2/5)).turn z) := by
  rw [twist_eq,(band (8/5)).outer (low_clear (((band (2/5)).turn_circ z).trans_le hl))]

theorem upper_turn (hl : ‖z-axle (8/5)‖ ≤ 7/20) :
    twist.map (xy z) = xy ((band (8/5)).turn z) := by
  rw [twist_eq,(band (2/5)).outer (high_clear hl)]

theorem in_one_core (hx : |x| < 1/16) (hy : active y) :
    ‖xy.symm (x,y)-axle (2/5)‖ < 69/200 ∨ ‖xy.symm (x,y)-axle (8/5)‖ < 69/200 := by
  have hh := hy.1
  rcases lt_abs.mp hy.2 with h|h
  · right
    apply small_radius hx
    rw [abs_le]; constructor <;> linarith [hh.2]
  left
  apply small_radius hx
  rw [abs_le]; constructor <;> linarith [hh.1]

theorem twist_core : FixCore twist := by
  intro x y hx hy
  have he : xy (xy.symm (x,y)) = (x,y) := xy.apply_symm_apply _
  rcases in_one_core hx hy with h|h
  · exact (congrArg twist.map he.symm).trans
      ((lower_turn (by linarith : ‖xy.symm (x,y)-axle (2/5)‖ ≤ 7/20)).trans
        ((congrArg xy ((band (2/5)).inner h.le)).trans he))
  exact (congrArg twist.map he.symm).trans
    ((upper_turn (by linarith : ‖xy.symm (x,y)-axle (8/5)‖ ≤ 7/20)).trans
      ((congrArg xy ((band (8/5)).inner h.le)).trans he))

end Water.Wrap
