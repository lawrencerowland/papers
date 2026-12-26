import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Pi.Bounds
import Water.FullSwing

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
namespace Survey
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! Pick times away from the moving cutoff, including when the
second column is selected after learning the first spot height.
A choice of x rules out at most one of two separated time bands. -/

def Room : ℕ → ℝ → ℝ → Prop
  | 0,a,b => ∀ u ∈ zone, ∃ t ∈ Ioo a b, Compass.index t = u
  | n+1,a,b => ∀ x : ℝ, ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧
      (x ≤ c ∨ 2*d ≤ x) ∧ Room n c d

theorem time_bands (n : ℕ) (hb : 0 < b) : ∃ a ∈ Ioo 0 b, Room n a b := by
  induction n generalizing b with
  | zero =>
    obtain ⟨k,hk,hw⟩ := window b⁻¹
    have h := (inv_pos.mpr hb).trans hk
    have hi : k⁻¹ < b := (inv_lt_comm₀ h hb).mpr hk
    have hh : (2*k)⁻¹ < k⁻¹ := inv_strictAnti₀ h (by linarith)
    refine ⟨(2*k)⁻¹,⟨by positivity,hh.trans hi⟩,?_⟩
    rw [Room]
    intro u hu
    obtain ⟨r,hr,_,he⟩ := (sample_turn (show u ∈ Icc (97:ℝ) 100 from
      ⟨by linarith [hu.1],hu.2⟩)).2
    refine ⟨_,⟨?_,(moment_bounds hw hr).2.trans hi⟩,(moment_dial hw hr).trans he⟩
    unfold moment
    exact inv_strictAnti₀ (by linarith [hw.big,hr.2]) (by linarith [hr.1])
  | succ n ih =>
    obtain ⟨a,ha,h₁⟩ := ih hb
    obtain ⟨c,hc,h₂⟩ := ih (half_pos ha.1)
    have hh : a/2 ≤ a := by linarith [ha.1]
    refine ⟨c,⟨hc.1,(hc.2.trans_le hh).trans ha.2⟩,?_⟩
    rw [Room]
    intro x
    rcases le_or_gt x a with he|he
    · exact ⟨a,b,hc.2.le.trans hh,ha.2,le_rfl,Or.inl he,h₁⟩
    exact ⟨c,a/2,le_rfl,hc.2,hh.trans ha.2.le,Or.inr (by linarith),h₂⟩

theorem unchanged (ha : 0 < a) (ht : t ∈ Ioo a b) (hx : x ≤ 0 ∨ 2*b ≤ x) (y : ℝ) :
    film t (x,y) = reference (x,y) := by
  have hp := ha.trans ht.1
  rw [plays hp]
  rcases hx with he|he
  · exact (left_view _ _ he y).1
  rw [narrow,away hp (by linarith [ht.2])]
  rfl

theorem mode_case (hx : x ≤ a ∨ 2*b ≤ x) :
    (x ≤ 0 ∨ 2*b ≤ x) ∨ (0 < x ∧ x ≤ a) := by
  rcases hx with h|h
  · rcases le_or_gt x 0 with h'|h'
    · exact Or.inl (Or.inl h')
    exact Or.inr ⟨h',h⟩
  exact Or.inl (Or.inr h)

theorem first_reply (ha : 0 < a) (ha' : a ≤ (1000000:ℝ)⁻¹)
    (hx : x ≤ a ∨ 2*b ≤ x) (y : ℝ) :
    ∃ D, scarce D 0.06002 ∧ ∃ w : ℝ, ∀ t ∈ Ioo a b, Compass.index t ∈ zone →
      Compass.index t ∉ D → film t (x,y) = w := by
  rcases mode_case hx with he|⟨hp,hq⟩
  · exact ⟨∅,⟨empty_subset _,MeasurableSet.empty,by simp;norm_num⟩,
      _,fun _ ht _ _ => unchanged ha ht he y⟩
  have hk := (le_inv_comm₀ hp (by norm_num : (0:ℝ)<1000000)).mp (hq.trans ha')
  obtain ⟨D,hD,w,hw⟩ := column_quiet hk y
  refine ⟨D,hD,w,fun t ht hu hd => ?_⟩
  rw [Compass.full (p:=(x,y)) (hq.trans_lt ht.1) (ha.trans ht.1)]
  simpa only [inv_inv] using hw _ hu hd

end Survey
end Water.Track
