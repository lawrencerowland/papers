import MountainPasses.Skyline

noncomputable section
open Real

namespace MountainPasses.Skyline.Camera

/-! A level rectilinear camera looking along the second horizontal coordinate.
The image plane is in front of the eye. Height arguments are relative to the
eye. A correction for the drop of the reference surface can be incorporated
in those arguments before projection. -/

def image (f x y z : ℝ) : ℝ × ℝ := (f*x/y, f*z/y)

theorem on_ray {f x y z : ℝ} (hy : 0 < y) :
    image f x y z = (f/y) • (x,z) ∧ (f/y)*y = f := by
  constructor
  · ext <;> simp [image] <;> ring
  · exact div_mul_cancel₀ _ hy.ne'

def imageGrade (p q : ℝ × ℝ) := (q.2 - p.2) / (q.1 - p.1)

def viewGrade (δ r s z w : ℝ) :=
  imageGrade (image 1 (-r*sin δ) (r*cos δ) z) (image 1 (s*sin δ) (s*cos δ) w)

/-- The focal length cancels for two rays at offsets ±δ from the optical axis. -/
theorem chord {f δ r s z w : ℝ} (hf : 0 < f) (hr : 0 < r) (hs : 0 < s)
    (ha : 0 < sin δ) (hb : 0 < cos δ) :
    imageGrade (image f (-r*sin δ) (r*cos δ) z) (image f (s*sin δ) (s*cos δ) w) =
      (w/s - z/r) / (2*sin δ) := by
  unfold imageGrade image
  dsimp
  have he : f*(s*sin δ)/(s*cos δ) - f*(-r*sin δ)/(r*cos δ) = 2*f*sin δ / cos δ := by
    field_simp
    ring
  rw [he]
  field_simp

theorem chord_angles {δ r s z w : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ha : 0 < sin δ) (hb : 0 < cos δ) :
    viewGrade δ r s z w =
      (tan (arctan (w/s)) - tan (arctan (z/r))) / (2*sin δ) := by
  rw [tan_arctan, tan_arctan]
  exact chord zero_lt_one hr hs ha hb

def run (δ r s : ℝ) :=
  √((s*sin δ - -r*sin δ)^2 + (s*cos δ - r*cos δ)^2)

/-- The plan distance between the same two ground points. -/
theorem run_sq (δ r s : ℝ) :
    run δ r s ^ 2 = (s-r)^2 + 4*r*s*sin δ^2 := by
  unfold run
  rw [Real.sq_sqrt (by positivity)]
  linear_combination (s - r)^2 * Real.sin_sq_add_cos_sq δ

theorem run_pos {δ r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ha : 0 < sin δ) :
    0 < run δ r s := by
  have hp : 0 < run δ r s ^ 2 := by rw [run_sq]; positivity
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) (by intro h; rw [← h] at hp; norm_num at hp)

/-- Exact signed decomposition of the image grade. The second term
accounts for the different distances of the two ends from the camera. -/
theorem perspective_grade {δ r s z w : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ha : 0 < sin δ) (hb : 0 < cos δ) :
    viewGrade δ r s z w =
      (run δ r s * ((w-z)/run δ r s) - (s-r) * ((w/s + z/r)/2)) / ((s+r)*sin δ) := by
  rw [viewGrade, chord zero_lt_one hr hs ha hb, mul_div_cancel₀ _ (run_pos hr hs ha).ne']
  field_simp
  ring

/-- Equal ranges give the same grade in the centred photograph and across
the straight map chord between its two source points. -/
theorem same_range {δ r z w : ℝ} (hr : 0 < r) (ha : 0 < sin δ) (hb : 0 < cos δ) :
    viewGrade δ r r z w = (w-z) / run δ r r := by
  have he : run δ r r = 2*r*sin δ := by
    have h := run_sq δ r r
    have hp := run_pos hr hr ha
    nlinarith [show 0 < 2*r*sin δ by positivity]
  rw [viewGrade,chord zero_lt_one hr hr ha hb,he]
  field_simp

/-- A quadratic drop k*r² (e.g. k = 1/(2R)) changes the signed image
grade by exactly -k*(s-r)/(2*sin δ). Heights z and w here are uncorrected. -/
theorem correction {δ r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ha : 0 < sin δ) (hb : 0 < cos δ) (z w k : ℝ) :
    viewGrade δ r s (z-k*r^2) (w-k*s^2) =
      viewGrade δ r s z w - k*(s-r)/(2*sin δ) := by
  unfold viewGrade
  rw [chord zero_lt_one hr hs ha hb, chord zero_lt_one hr hs ha hb]
  field_simp
  ring

end MountainPasses.Skyline.Camera
