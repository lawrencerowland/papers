import Grooves.TrackCost
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Tilt
open Route
variable (A : Tilt) (B : Pulse) {n i : ℕ} {x y t a b d e : ℝ} {p q u v : Plane} {N : Ruler}

theorem by_clock (clock : ℝ → ℝ) (hc : Continuous clock)
    (hm : StrictMonoOn clock reach) (h0 : clock (-1) = 0) (h1 : clock 1 = d)
    (hv : ∀ x ∈ reach, ∀ y ∈ reach, x ≤ y →
      N.step (A.track x) (A.track y) ≤ clock y-clock x) :
    fitsR N (A.mapH B) d 400 := by
  have l : (-1:ℝ) ∈ reach := ⟨le_rfl,by norm_num⟩
  have r : (1:ℝ) ∈ reach := ⟨by norm_num,le_rfl⟩
  have hd : 0 ≤ d := h0 ▸ h1 ▸ hm.monotoneOn l r l.2
  let c (t : ℝ) := max 0 (min d t)
  have hz : c 0 = 0 := by simp [c,hd]
  have hr : c d = d := by simp [c,hd]
  have he (t : ℝ) : ∃ x ∈ reach, clock x = c t :=
    intermediate_value_Icc l.2 hc.continuousOn (show c t ∈ Icc (clock (-1)) (clock 1) by
      rw [h0,h1]
      exact ⟨le_max_left _ _,max_le hd (min_le_left _ _)⟩)
  choose x hx hx' using he
  have x0 : x 0 = -1 := hm.injOn (hx 0) l (by rw [hx',hz,h0])
  have x1 : x d = 1 := hm.injOn (hx d) r (by rw [hx',hr,h1])
  have xm : Monotone x := by
    intro s t hst
    apply (hm.le_iff_le (hx s) (hx t)).mp
    rw [hx',hx']
    exact max_le_max le_rfl (min_le_min le_rfl hst)
  have speed (s t : ℝ) (hst : s ≤ t) :
      N.step (A.track (x s)) (A.track (x t)) ≤ t-s := by
    apply (hv _ (hx s) _ (hx t) (xm hst)).trans
    rw [hx',hx']
    unfold c
    simp only [max_def,min_def]
    split_ifs <;> linarith
  let T : Journey N P Q d := ⟨A.track ∘ x,hd,by simp [x0,A.starts],by simp [x1,A.stops],
    fun t => A.inside (hx t),speed⟩
  refine ⟨T,A.cost ∘ x,?_,?_⟩
  · simp [x0,x1,A.cost_stop,A.cost_start]
  intro s t _ hst _
  simp only [T,Function.comp_apply,A.track_level B (hx s),A.track_level B (hx t)]
  exact A.charge (hx s) (hx t) (xm hst)

theorem warp_lip (hx : x ∈ reach) (hy : y ∈ reach) (hxy : x ≤ y) :
    |warp y-warp x| ≤ 6*(y-x) := by
  have h : |y^2-x^2| ≤ 2*(y-x) := by
    rw [show y^2-x^2 = (y-x)*(y+x) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy),mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hx.1],by linarith [hy.2]⟩)
      (sub_nonneg.mpr hxy)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [abs_le,warp,warp,min_def,min_def]
  split_ifs <;> constructor <;> linarith

theorem bend (hx : x ∈ reach) (hy : y ∈ reach) (hxy : x ≤ y) :
    |A.ordinate y-A.ordinate x-(y-x)| ≤ 6*A.β*(y-x) := by
  rw [ordinate,ordinate,show y+A.β*warp y-(x+A.β*warp x)-(y-x) =
    A.β*(warp y-warp x) by ring,abs_mul,abs_of_pos A.bp]
  linarith [mul_le_mul_of_nonneg_left (warp_lip hx hy hxy) A.bp.le]

@[fun_prop] theorem ord_cont : Continuous A.ordinate := by
  unfold ordinate warp
  fun_prop
theorem ord_first : A.ordinate (-1) = -1 := by norm_num [ordinate,warp]
theorem ord_last : A.ordinate 1 = 1 := by norm_num [ordinate,warp]

end Tilt

end Sharp
end Grooves
