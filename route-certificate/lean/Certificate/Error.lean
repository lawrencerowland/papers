import Certificate.Basic
import Climb.AllRulers

noncomputable section
open Set TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
open Detours.Descent (Account)
namespace Route

variable {N : Ruler} {f h : Plane → ℝ} {a b c d r s α L R K : ℝ}

/-- A bound on differences of the height errors in the chosen ground norm. -/
def Drift (N : Ruler) (f h : Plane → ℝ) (s : ℝ) :=
  0 ≤ s ∧ ∀ x ∈ frame, ∀ y ∈ frame,
    |(h x - f x) - (h y - f y)| ≤ s * N.step x y

def Calibrated (N : Ruler) (f h : Plane → ℝ) (s : ℝ) :=
  Drift N f h s ∧ h P - f P = h Q - f Q

theorem Calibrated.symm (e : Calibrated N f h s) : Calibrated N h f s := by
  refine ⟨⟨e.1.1,?_⟩,by linarith [e.2]⟩
  intro x hx y hy
  rw [show f x-h x-(f y-h y) = -((h x-f x)-(h y-f y)) by ring,abs_neg]
  exact e.1.2 _ hx _ hy

/-- Account follows the original convention of summing drops. This version
retains the endpoint correction with its sign, even for unequal errors. -/
theorem charge_drift (e : Drift N f h s) {T : Journey N P Q d}
    (hc : billedR f T c) :
    billedR h T (c + (s*d + (h P-f P) - (h Q-f Q))/2) := by
  obtain ⟨w,hw,hinc⟩ := T.bill.mp hc
  apply T.bill.mpr
  refine ⟨fun t => w t + (s*t - (h (T.go t)-f (T.go t)))/2,?_,?_⟩
  · simp only [T.start,T.stop]
    linarith
  intro u v hu huv hv
  have he := abs_le.mp ((e.2 _ (T.inside u) _ (T.inside v)).trans
    (mul_le_mul_of_nonneg_left (T.speed u v huv) e.1))
  obtain ⟨i,j⟩ := hinc _ _ hu huv hv
  simp only [Function.comp_apply] at j ⊢
  constructor <;> linarith [he.1,he.2]

theorem charge_error (e : Calibrated N f h s) {T : Journey N P Q d}
    (hc : billedR f T c) : billedR h T (c+s*d/2) := by
  have v := charge_drift e.1 hc
  rwa [e.2,add_sub_cancel_right] at v

theorem fit_error (e : Calibrated N f h s) (hc : fitsR N f d c) :
    fitsR N h d (c+s*d/2) := by
  obtain ⟨T,ht⟩ := hc
  exact ⟨T,T.bill.mp (charge_error e (T.bill.mpr ht))⟩

def climbsAtMost (f : Plane → ℝ) (T : Journey N P Q d) (c : ℝ) :=
  ∀ (n : ℕ) (τ : ℕ → ℝ), Monotone τ → τ 0 = -1 → τ n = 1 →
    ∑ i ∈ Finset.range n, max (f (T.go (d*((τ (i+1)+1)/2))) -
      f (T.go (d*((τ i+1)/2)))) 0 ≤ c

theorem climb_error (hf : Admissible f) (hh : Admissible h)
    (e : Calibrated N f h s) (T : Journey N P Q d) (hc : climbsAtMost f T c) :
    climbsAtMost h T (c+s*d/2) :=
  (ascent hh T).mp (charge_error e ((ascent hf T).mpr hc))

end Route
