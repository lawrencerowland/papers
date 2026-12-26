import Detours.DipChecks

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

/- A shoulder with a flat top. Its height is just above the pass.
   The taller part of the ridge moves entirely on this top. -/
def broad (c x : ℝ) := S (64*(1-256*(x-c)^2))
def narrow (K z x : ℝ) := S (1-K*(x-z)^2)
def width (y c : ℝ) :=
  256 + (3840 + 17179869184*c^2)*(1-S (128*y-1))
def baseHeight (y : ℝ) :=
  (1-S (64*y-1))*(400*S (y/2) + 100*S y)
def rest (y : ℝ) := extra y - baseHeight y
def displace (y u : ℝ) := Descent.amplitude*(1-S (256*y-1))*u
def swing (N : Plan) (y : ℝ) := displace y (sin (angle (frequency N) (4*y)))
def top (L : ℝ → ℝ) (y c : ℝ) := S (2*y-1) + L y*c
def profile (L : ℝ → ℝ) (y c x : ℝ) :=
  baseHeight y * broad c x + rest y * narrow (width y c) (top L y c) x
def plain (N : Plan) (L : ℝ → ℝ) (p : Plane) :=
  taper p.1 * (foot p.2 * factor p.1 p.2 + profile L p.2 (swing N p.2) p.1)
def mapHill (N : Plan) (L : ℝ → ℝ) := (plain N L ∘ across.map) ∘ wrap.map

structure Slider (L : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ L
  range : ∀ y, L y ∈ Icc (0:ℝ) 1

def still : ℝ → ℝ := fun _ => 0
def slide (k : ℕ) (y : ℝ) := S ((1-(k:ℝ)*y)*(2*k)+1)
theorem fixed_slider : Slider still :=
  ⟨contDiff_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
theorem moving_slider (k : ℕ) : Slider (slide k) :=
  ⟨by unfold slide;fun_prop,fun _ =>
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩⟩

variable {L : ℝ → ℝ} {N : Plan} {x y c K z : ℝ}

theorem swing_bound (N : Plan) (y : ℝ) : |swing N y| ≤ Descent.amplitude := by
  have ha : 0 < Descent.amplitude := by norm_num [Descent.amplitude]
  unfold swing displace
  rw [abs_mul,abs_mul,abs_of_pos ha,
    abs_of_nonneg (sub_nonneg.mpr (smoothTransition.le_one _))]
  exact (mul_le_of_le_one_right (mul_nonneg ha.le (sub_nonneg.mpr (smoothTransition.le_one _))) (abs_sin_le_one _)).trans
    (mul_le_of_le_one_right ha.le (sub_le_self _ (smoothTransition.nonneg _)))

theorem swing_zero (N : Plan) (hy : 1/128 ≤ y) : swing N y = 0 := by
  simp [swing,displace,smoothTransition.one_of_one_le (show 1 ≤ 256*y-1 by linarith)]

theorem wmin (y c : ℝ) : 256 ≤ width y c :=
  le_add_of_nonneg_right (mul_nonneg (by positivity)
    (sub_nonneg.mpr (smoothTransition.le_one _)))

theorem wmax (c : ℝ) (hy : 1/64 ≤ y) : width y c = 256 := by
  simp [width,smoothTransition.one_of_one_le (show 1 ≤ 128*y-1 by linarith)]

theorem wthin (c : ℝ) (hy : y ≤ 1/128) :
    width y c = 4096 + 17179869184*c^2 := by
  rw [width,smoothTransition.zero_of_nonpos (show 128*y-1 ≤ 0 by linarith)]
  ring

theorem broad_in (h : broad c x ≠ 0) : |x-c| < 1/16 := by
  by_contra! ht
  apply h
  have hh := pow_le_pow_left₀ (by norm_num) ht 2
  rw [sq_abs] at hh
  exact smoothTransition.zero_of_nonpos (by linarith)

theorem broad_one (h : |x-c| ≤ 252/4096) : broad c x = 1 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  exact smoothTransition.one_of_one_le (by linarith)

theorem inside_width (hk : 256 ≤ K) (h : narrow K z x ≠ 0) :
    |x-z| < 1/16 := by
  by_contra! ht
  apply h
  have hh := pow_le_pow_left₀ (by norm_num) ht 2
  rw [sq_abs] at hh
  exact smoothTransition.zero_of_nonpos
    (by linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (x-z))])

theorem small_top (L : ℝ → ℝ) (c : ℝ) (hy : y ≤ 1/32) : top L y c = L y*c := by
  rw [top,smoothTransition.zero_of_nonpos (by linarith : 2*y-1 ≤ 0),zero_add]

theorem on_platform (hL : Slider L) (hc : |c| ≤ Descent.amplitude) (hy : y ≤ 1/128)
    (h : narrow (width y c) (top L y c) x ≠ 0) : broad c x = 1 := by
  have ht := hL.range y
  have hu : |top L y c-c| ≤ |c| := by
    rw [small_top _ _ (by linarith),← sub_one_mul,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hw : width y c*(x-top L y c)^2 < 1 :=
    lt_of_not_ge fun he => h (smoothTransition.zero_of_nonpos (by linarith))
  rw [wthin _ hy] at hw
  apply broad_one
  have hh := abs_sub_le x (top L y c) c
  rcases le_or_gt |c| (1/32) with hc'|hc'
  · have hz : |x-top L y c| < 1/64 := by
      by_contra! hn
      have hb := pow_le_pow_left₀ (by norm_num) hn 2
      rw [sq_abs] at hb
      nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (x-top L y c))]
    linarith
  have hz : |x-top L y c| < 1/4096 := by
    by_contra! hn
    have hb := pow_le_pow_left₀ (by norm_num) hn 2
    have ha := pow_le_pow_left₀ (by norm_num) hc'.le 2
    rw [sq_abs] at ha hb
    linarith [mul_le_mul ha hb (by norm_num) (sq_nonneg c)]
  unfold Descent.amplitude at hc
  linarith

end Bank
end Detours
