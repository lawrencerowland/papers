import Climb.Detection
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

open Climb.Ring

/-- The pattern of the discrepancy is fixed before the number of bends is chosen.
The two functions at parameter 1 here are only auxiliary smooth functions. -/
def pattern : Plane → ℝ := (1/40:ℝ) • (land 0 1 false - land 0 1 true)

theorem pattern_smooth : ContDiff ℝ ∞ pattern :=
  ((Ring.smooth 0 1 false).sub (Ring.smooth 0 1 true)).const_smul (1/40:ℝ)

theorem same_pattern (k i j η u x y) :
    chart k i η u x y - chart k j η u x y =
      η * (chart 0 i 1 u x y - chart 0 j 1 u x y) := by
  by_cases hp : Patch x y
  · simp only [patch_eval _ _ _ _ hp]
    ring
  have hx (k η) : chart k i η u x y = chart k j η u x y :=
    Classical.byContradiction fun hh => hp (patch_of_ne hh)
  rw [hx,hx 0,sub_self,sub_self,mul_zero]

theorem fixed_change (k : ℕ) (ε : ℝ) :
    land k (ε/40) false - land k (ε/40) true = ε • pattern := by
  ext ⟨x,y⟩
  simp only [Pi.sub_apply,Pi.smul_apply,pattern,smul_eq_mul]
  rcases le_total y 0 with h|h
  · simp only [south _ _ _ _ h]
    rw [same_pattern k]
    ring
  simp only [north _ _ _ _ h]
  rw [same_pattern 0 _ _ (ε/40)]
  ring

theorem fixed_family (hε : ε ∈ Ioc (0:ℝ) 0.001) :
    ∃ f g, witness f g ε ∧ f - g = ε • pattern := by
  obtain ⟨n,hn,hl⟩ := select hε
  have he : Ring.Small (ε/40) := ⟨by linarith [hε.1],by linarith [hε.2]⟩
  have h₁ : Narrow (ε/40) (n+1) := by unfold Narrow;unfold scaled at hn; linarith
  refine ⟨_,_,⟨⟨all_equal he h₁,fun N => every N he hn false true⟩,fun p => ?_,?_⟩,
    fixed_change (n+1) ε⟩
  · linarith [small_change he (n+1) false true p]
  intro N
  exact ⟨menu_for hε he n hn hl N,fun φ hc hm hp =>
    blind_agree N he (limited hε.1 he hn hp) hc hm false true⟩

theorem coefficients (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ j ≤ m, ∀ p ∈ frame,
    ‖iteratedFDeriv ℝ j pattern p‖ ≤ C := by
  have bound (j : ℕ) := frame_compact.exists_bound_of_continuousOn
    (pattern_smooth.continuous_iteratedFDeriv (m := j)
      (WithTop.coe_le_coe.mpr (le_top : (j:ℕ∞) ≤ ⊤))).continuousOn
  induction m with
  | zero =>
    obtain ⟨D,hD⟩ := bound 0
    refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),?_⟩
    intro j hj p hp
    have he : j = 0 := by omega
    subst j
    exact (hD p hp).trans (le_max_right _ _)
  | succ m ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨D,hD⟩ := bound (m+1)
    refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
    intro j hj p hp
    rcases Nat.eq_or_lt_of_le hj with h|h
    · subst j;exact (hD p hp).trans (le_max_right _ _)
    exact (hc j (by omega) p hp).trans (le_max_left _ _)

end Climb.Map
