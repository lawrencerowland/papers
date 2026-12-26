import Detours.DipRunner
import Detours.RandomSurvey

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Waves.Route Collection Fieldwork

variable {R : ℝ → ℝ} {N M : Plan} {k : ℕ} {ε : ℝ}

theorem left_side_fixed (N M : Plan) (p : Plane) (h : p.1 ≤ 0) : hills N p = hills M p := by
  rw [hills,hills]
  let v (N : Plan) := sway (frequency N)
  have hr (N) : land (v N) p =
      profile3D (Last.hill (v N p.1)) (⟨p.1,p.2⟩:ℂ) :=
    same_row (v N) (⟨p.1,p.2⟩:ℂ)
  rw [hr N,hr M]
  by_contra hn
  exact h.not_gt (small_bend (Last.limited hn).2).2.1

theorem pick_column (p : Plane) (he : N (cell (4*p.1)) = M (cell (4*p.1))) :
    hills N p = hills M p := by
  let v (N : Plan) := sway (frequency N)
  have hr (N) : hills N p =
      profile3D (Last.hill (v N p.1)) (⟨p.1,p.2⟩:ℂ) :=
    same_row (v N) (⟨p.1,p.2⟩:ℂ)
  have hq : v N p.1 = v M p.1 := by
    unfold v sway angle frequency
    rw [he]
  rw [hr N,hr M,hq]

theorem changed_near (R : ℝ → ℝ) (hk : 2049 ≤ k) (p : Plane) (hp : p.1 < edge k) :
    hills (altered R k) p = hills (schedule R) p := by
  rcases le_or_gt p.1 0 with h|h
  · exact left_side_fixed _ _ _ h
  apply pick_column
  have hm : k ≤ cell (4*p.1) := by
    apply Nat.le_floor
    rw [← one_div,le_div_iff₀ (by positivity)]
    rw [edge,within,add_zero,lt_div_iff₀
      (by have : 0 < k := by omega
          positivity)] at hp
    linarith
  exact if_neg (not_lt.mpr (max_le (hk.trans hm) hm))

theorem same_far (R : ℝ → ℝ) (hk : 2049 ≤ k) (p : Plane) (hp : edge k < p.1) :
    hills (altered R k) p = hills one p := by
  apply pick_column
  have h : 0 < k := by omega
  have hh := (positive h).trans hp
  have hu : cell (4*p.1) < k := by
    apply (Nat.floor_lt (by positivity : 0 ≤ (4*p.1)⁻¹)).mpr
    rw [← one_div,div_lt_iff₀ (by positivity)]
    rw [edge,within,add_zero,div_lt_iff₀ (by positivity)] at hp
    linarith
  exact if_pos (hu.trans_le (le_max_right _ _))

theorem fixed_smooth : ContDiff ℝ ∞ (hills one) := (valid_land (works_sway one_slow)).smooth
theorem family_smooth (hR : Subpower R) (k : ℕ) : ContDiff ℝ ∞ (hills (altered R k)) :=
  (valid_land (works_sway (altered_slow hR k))).smooth

theorem same_seam (hR : Subpower R) (m : ℕ) (he : 0 < ε) :
    ∀ᶠ k in atTop, closeThrough m ε (hills (altered R k)) (hills one) := by
  have h : ContDiff ℝ ∞ (hills (schedule R)) := (valid_land (works_sway (slow_schedule hR))).smooth
  obtain ⟨a,ha,hu⟩ := thin_strip h fixed_smooth (fun q h => left_side_fixed _ _ q h.le) he m
  filter_upwards [eventually_ge_atTop 2049,
    edge_limit.eventually (eventually_lt_nhds ha)] with k hk hv
  intro j hj p hp
  rcases le_or_gt p.1 (edge k) with hx|hx
  · rw [left_join (family_smooth hR k) h (changed_near R hk) hx j]
    exact hu _ hj _ hp (hx.trans hv.le)
  rw [right_join (same_far R hk) hx j,sub_self,norm_zero]
  exact he

theorem same_line (hR : Subpower R) (x : ℝ) :
    ∀ᶠ k in atTop, readLine (hills (altered R k)) x = readLine (hills one) x := by
  rcases le_or_gt x 0 with hx|hx
  · apply Eventually.of_forall
    intro k
    exact funext fun y => Prod.ext (left_side_fixed _ _ (x,y) hx)
      (funext fun j => left_join (family_smooth hR k) fixed_smooth
        (fun q h => left_side_fixed _ _ q h.le) hx j)
  filter_upwards [eventually_ge_atTop 2049,
    edge_limit.eventually (eventually_lt_nhds hx)] with k hk hv
  exact funext fun y => Prod.ext (same_far R hk (x,y) hv)
    (funext fun j => right_join (same_far R hk) hv j)

end Descent
end Detours
