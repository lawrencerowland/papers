import Detours.ExpenseChord

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

def tilt (f : Plane → ℝ) (t : ℝ) (p : Plane) := f p - t * (p.1 + p.2)
def slope (f : Plane → ℝ) (p : Plane) := fderiv ℝ f p (0,1)

variable {t x y B d η : ℝ} {f : Plane → ℝ}

theorem tilt_cont (hf : Continuous f) (t : ℝ) : Continuous (tilt f t) := by
  unfold tilt
  fun_prop

theorem slope_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (slope f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem tilted_deriv (hf : ContDiff ℝ ∞ f) (x y t : ℝ) :
    deriv (fun z => tilt f t (x,z)) y = slope f (x,y) - t := by
  obtain ⟨hd,he⟩ := line_derivative f hf x
  have hh := ((hd y).hasDerivAt.sub
    (((hasDerivAt_const y x).add (hasDerivAt_id' y)).const_mul t)).deriv
  rw [he] at hh
  simpa only [tilt,slope,zero_add,mul_one] using hh

theorem swap_tilt (f : Plane → ℝ) (t : ℝ) : other (tilt f t) = tilt (other f) t := by
  ext p
  simp only [other,tilt,add_comm p.2 p.1]

theorem Can.tilted (h : Can f P Q d B) (ht : |t| ≤ η) :
    Can (tilt f t) P Q d (B + η*d) := by
  obtain ⟨T,w,hb,hw⟩ := h
  refine ⟨T,fun x => w x + η*x,by linarith,?_⟩
  intro x y hx hxy hy
  have hη := (abs_nonneg t).trans ht
  obtain ⟨hm,hg⟩ := hw x y hx hxy hy
  have hh : t*((T.go y).1+(T.go y).2 - ((T.go x).1+(T.go x).2)) ≤ η*(y-x) := by
    apply (le_abs_self _).trans
    rw [abs_mul,add_sub_add_comm]
    refine mul_le_mul ht ?_ (abs_nonneg _) hη
    apply (abs_add_le _ _).trans
    rw [abs_sub_comm (T.go y).1,abs_sub_comm (T.go y).2]
    exact T.speed x y hxy
  simp only [Function.comp_apply,tilt] at hg ⊢
  constructor <;> nlinarith

theorem Can.untilted (h : Can (tilt f t) P Q d B) (ht : |t| ≤ η) :
    Can f P Q d (B + η*d) := by
  have hs := h.tilted (show |-t| ≤ η by simpa using ht)
  rwa [show tilt (tilt f t) (-t) = f from funext (fun x => by unfold tilt;ring)] at hs

end Descent
end Detours
