import Climb.Positions
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb.Ring


variable {x y X Y a r t : ℝ} {F : ℝ → ℝ → ℝ}

def Higher (F : ℝ → ℝ → ℝ) (x y : ℝ) := ∀ r : ℝ, 0 < r →
  ∃ X Y, |X-x| < r ∧ |Y-y| < r ∧ F x y < F X Y

theorem up_near (hr : 0 < r) (ha : x < a) : ∃ X ∈ Ioo x a, |X-x| < r := by
  obtain ⟨z,h,k⟩ := exists_between (lt_min ha (by linarith : x < x+r))
  exact ⟨z,⟨h,(lt_min_iff.mp k).1⟩,abs_lt.mpr ⟨by linarith,by linarith [(lt_min_iff.mp k).2]⟩⟩

theorem down_near (hr : 0 < r) (ha : a < x) : ∃ X ∈ Ioo a x, |X-x| < r := by
  obtain ⟨z,h,k⟩ := exists_between (max_lt ha (by linarith : x-r < x))
  exact ⟨z,⟨(max_lt_iff.mp h).1,k⟩,abs_lt.mpr ⟨by linarith [(max_lt_iff.mp h).2],by linarith⟩⟩

theorem shrink_near (hr : 0 < r) (ha : 0 ≤ a) (hx : a < |x|) :
    ∃ X, |X-x| < r ∧ a < |X| ∧ |X| < |x| ∧ (x ≤ 0 → X ≤ 0) ∧ (0 ≤ x → 0 ≤ X) := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx ⊢
    obtain ⟨X,⟨hl,hu⟩,he⟩ := down_near hr hx
    have hp : 0 ≤ X := by linarith
    exact ⟨X,he,by rwa [abs_of_nonneg hp],by rwa [abs_of_nonneg hp],by intro; linarith,fun _ => hp⟩
  rw [abs_of_nonpos h] at hx ⊢
  obtain ⟨X,⟨hl,hu⟩,he⟩ := up_near hr (show x < -a by linarith)
  have hp : X ≤ 0 := by linarith
  refine ⟨X,he,?_,?_,fun _ => hp,by intro;linarith⟩ <;> rw [abs_of_nonpos hp] <;> linarith

theorem expand_near (hr : 0 < r) (hx : |x| < a) :
    ∃ X, |X-x| < r ∧ |x| < |X| ∧ |X| < a ∧ (x < 0 → X < 0) ∧ (0 ≤ x → 0 < X) := by
  rcases le_or_gt 0 x with h|h
  · rw [abs_of_nonneg h] at hx ⊢
    obtain ⟨X,⟨hl,hu⟩,he⟩ := up_near hr hx
    have hp : 0 < X := by linarith
    exact ⟨X,he,by rwa [abs_of_pos hp],by rwa [abs_of_pos hp],by intro; linarith,fun _ => hp⟩
  rw [abs_of_neg h] at hx ⊢
  obtain ⟨X,⟨hl,hu⟩,he⟩ := down_near hr (show -a < x by linarith)
  have hp : X < 0 := by linarith
  refine ⟨X,he,?_,?_,fun _ => hp,by intro;linarith⟩ <;> rw [abs_of_neg hp] <;> linarith

theorem side_vertical (x : ℝ) : Continuous (layer x) := by
  unfold layer
  exact continuous_const.sub (continuous_const.mul (continuous_const.sub long_smooth.continuous))

theorem side_horizontal (y : ℝ) : Continuous (fun x => layer x y) := by
  unfold layer
  exact continuous_const.sub ((continuous_const.sub side_smooth.continuous).mul continuous_const)

theorem within_real {P : ℝ → Prop} (h : ∀ᶠ z in 𝓝 x, P z) (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∀ z, |z-x| < s → P z := by
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min r δ,lt_min hr hδ,min_le_left ..,fun z hz => hh ?_⟩
  rw [Real.dist_eq]
  exact (lt_min_iff.mp hz).2

theorem closer (hx : x ≠ a) (hr : 0 < r) :
    ∃ X, |X-x| < r ∧ |X-a| < |x-a| ∧ (x < a → x < X ∧ X < a) ∧ (a < x → a < X ∧ X < x) := by
  rcases hx.lt_or_gt with h|h
  · obtain ⟨X,hX,hh⟩ := up_near hr h
    exact ⟨X,hh,by rw [abs_of_neg (sub_neg.mpr hX.2),abs_of_neg (sub_neg.mpr h)];linarith [hX.1],
      fun _ => hX,by intro;linarith⟩
  obtain ⟨X,hX,hh⟩ := down_near hr h
  exact ⟨X,hh,by rw [abs_of_pos (sub_pos.mpr hX.1),abs_of_pos (sub_pos.mpr h)];linarith [hX.2],
    by intro;linarith,fun _ => hX⟩

theorem sameX (hr : 0 < r) (h : |Y-y| < r) (hh : F x y < F x Y) :
    ∃ X Y, |X-x| < r ∧ |Y-y| < r ∧ F x y < F X Y := ⟨x,Y,by simpa using hr,h,hh⟩

theorem sameY (hr : 0 < r) (h : |X-x| < r) (hh : F x y < F X y) :
    ∃ X Y, |X-x| < r ∧ |Y-y| < r ∧ F x y < F X Y := ⟨X,y,h,by simpa using hr,hh⟩

end Climb.Ring
