import Climb.Markers
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

open Climb.Ring

def stripe (η t : ℝ) := tilt η (t-1) t (long t)
def baseline (η t : ℝ) := Ring.high η (mark (-1) (t-1)) (long t)

theorem diag_height (k η i) (ht : t ∈ Icc (0:ℝ) 1) :
    land k η i (t-1,t-1) = baseline η t - depth η 0 (long t)*stripe η t := by
  have hx : |t-1| ≤ 1.2 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hx' : |t-1| ≤ 1.6 := by linarith
  rw [at_south k η i _ ht.2,chart,edge_one hx',one_mul,one_mul,zone,layer_mid hx,
    Climb.Ring.raw,lift_front _ _ ht.1,baseline,stripe]
  rcases le_total t 0.5 with h|h
  · rw [away k (t-1) t (long t) (by
      linarith [neg_le_abs (t-1-centre k (long t)),(centre_range k (long t)).1]),one_mul]
  rw [depth_right _ _ (long_half.ge.trans (long_mono (by norm_num) ht h)),mul_zero]

theorem diag_range (he : Small η) (ht : t ∈ Icc (0:ℝ) 1) :
    stripe η t ∈ Icc (0:ℝ) 1 := by
  have hx : |t-1| ≤ 1.6 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨(tilt_pos he ⟨by linarith [ht.1],by linarith [ht.2]⟩
    (by rw [abs_of_nonneg ht.1];exact ht.2) _).le,?_⟩
  exact sub_le_self _ (mul_nonneg (mul_nonneg he.1.le (b5 _).1)
    (mul_nonneg ht.1 (pitch_inside hx).le))

theorem stripe_anti (he : Small η) : AntitoneOn (stripe η) (Icc 0 1) := by
  intro s hs t ht hst
  have hx : |s-1| ≤ 1.6 := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hp : pitch (s-1) s ≤ pitch (t-1) t :=
    mul_le_mul hst (by nlinarith [ht.2]) (pitch_inside hx).le ht.1
  apply sub_le_sub_left
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mo5 (long_mono hs ht hst)) he.1.le) hp
    (mul_nonneg hs.1 (pitch_inside hx).le) (mul_nonneg he.1.le (b5 _).1)

theorem baseline_anti (he : Small η) : AntitoneOn (baseline η) (Icc 0 1) := by
  intro s hs t ht hst
  have hm : mark (-1) (s-1) ≤ mark (-1) (t-1) := by unfold mark; nlinarith [hs.1]
  have hx : s-1 ∈ strip := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  exact (high_weak_mark he hm _).trans
    ((high_anti he (mark_range okN hx)).antitoneOn (long_range _) (long_range _)
      (long_mono hs ht hst))

end Climb.Map
