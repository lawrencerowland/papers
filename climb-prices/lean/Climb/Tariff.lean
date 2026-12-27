import Climb.AllRulers
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

variable {l w ε : ℝ} {φ : ℝ → ℝ}

def optimal (N : Ruler) (f : Plane → ℝ) (φ : ℝ → ℝ) (d c : ℝ) :=
  fitsR N f d c ∧ ∀ e a, fitsR N f e a → d+φ c ≤ e+φ a

def succeeds (f : Plane → ℝ) (φ : ℝ → ℝ) (T : Journey N P Q d) (c : ℝ) :=
  billedR f T c ∧ optimal N f φ d c

def matching (N : Ruler) (f g : Plane → ℝ) (φ : ℝ → ℝ) :=
  ∀ d : ℝ, ∀ T : Journey N P Q d, ∀ c : ℝ,
    (succeeds f φ T c ↔ succeeds g φ T c) ∧
    (succeeds f φ T c → ∀ t ∈ Icc (0:ℝ) d, f (T.go t) = g (T.go t))

def excess (w l c : ℝ) := l*max (c-w) 0

theorem fee_cont (w l : ℝ) : Continuous (excess w l) := by unfold excess;fun_prop

theorem fee_mono (w : ℝ) (hl : 0 ≤ l) : Monotone (excess w l) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub h (le_refl w)) le_rfl) hl

theorem fee_step (w : ℝ) (hl : 0 ≤ l) (hab : a ≤ b) :
    excess w l b - excess w l a ≤ l*(b-a) := by
  unfold excess
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hl
  rcases le_total w b with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith [le_max_left (a-w) 0]
  rw [max_eq_right (sub_nonpos.mpr h)]
  linarith [le_max_right (a-w) 0]

theorem fee_zero (l : ℝ) (h : c ≤ w) : excess w l c = 0 := by
  rw [excess,max_eq_right (sub_nonpos.mpr h),mul_zero]

theorem fee_floor (w c : ℝ) (hl : 0 ≤ l) : l*(c-w) ≤ excess w l c :=
  mul_le_mul_of_nonneg_left (le_max_left _ _) hl

theorem fee_nonneg (w c : ℝ) (hl : 0 ≤ l) : 0 ≤ excess w l c :=
  mul_nonneg hl (le_max_right _ _)

theorem lip_on (hf : Admissible f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ frame, ∀ q ∈ frame, |f p - f q| ≤ L * dist p q := by
  obtain ⟨L,hL⟩ := frame_compact.exists_bound_of_continuousOn
    (hf.smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro p hp q hq
  rw [← Real.norm_eq_abs,dist_eq_norm p q]
  exact frame_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.smooth.differentiable (by norm_num) z)
    (fun z hz => (hL z hz).trans (le_max_left _ _)) hq hp

theorem cap_bill (N : Ruler) (hf : Admissible f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ d, ∀ T : Journey N P Q d, Account (f ∘ T.go) 0 d (L*d) := by
  obtain ⟨L,hL,h⟩ := lip_on hf
  refine ⟨L,hL,?_⟩
  intro d T
  refine ⟨fun t => L*t,by simp,?_⟩
  intro s t _ hst _
  refine ⟨mul_le_mul_of_nonneg_left hst hL,?_⟩
  have hu : dist (T.go s) (T.go t) ≤ N.step (T.go s) (T.go t) := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le (N.horiz _ _) (N.vert _ _)
  rw [← mul_sub]
  exact (le_abs_self _).trans ((h _ (T.inside s) _ (T.inside t)).trans
    (mul_le_mul_of_nonneg_left (hu.trans (T.speed _ _ hst)) hL))

end Climb.Map
