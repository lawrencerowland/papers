import Detours.Seams

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

open Water.Last Ridge
variable {F : Plan} {k n : ℕ}

def late (k : ℕ) (F : Plan) (n : ℕ) := F n - F k

theorem late_mono (hm : Monotone F) (k : ℕ) : Monotone (late k F) :=
  fun _ _ h => Nat.sub_le_sub_right (hm h) _

theorem late_slow (hs : slowCount F) (k : ℕ) : slowCount (late k F) := by
  intro c hc
  filter_upwards [hs c hc] with n hn
  exact le_trans (Nat.cast_le.mpr (Nat.sub_le (F n) (F k))) hn

theorem late_many (hu : Tendsto F atTop atTop) (k : ℕ) :
    Tendsto (late k F) atTop atTop := (tendsto_sub_atTop_nat (F k)).comp hu

theorem silent (hm : Monotone F) (k : ℕ) :
    Agree k (increments (late k F)) (fun _ => 0) := by
  intro n hn
  have he (i : ℕ) (hi : i ≤ k) : late k F i = 0 := Nat.sub_eq_zero_of_le (hm hi)
  simp [increments,Route.count,he _ hn.le,he _ (Nat.succ_le_of_lt hn)]

theorem active_tail (hm : Monotone F) (hk : 33 ≤ k) (hn : k ≤ n) :
    increments (late k F) n = increments F n := by
  have hh := hm hn
  unfold increments Route.count late
  simp only [if_neg (by omega : ¬ n+1 ≤ 32),if_neg (by omega : ¬ n ≤ 32)]
  omega

theorem rests (N : Plan) (p : Plane) (hp : p.1 ≤ 0) :
    mountain N p = Last.hill 0 p := by
  rw [← zero_design]
  by_contra h
  exact hp.not_gt (row_bound (x:=p.1) (y:=p.2) h).1.1

theorem near_part (hm : Monotone F) (hk : 33 ≤ k) (p : Plane) (hp : p.1 < edge k) :
    mountain (increments (late k F)) p = mountain (increments F) p := by
  rcases le_or_gt p.1 0 with h|h
  · exact (rests _ p h).trans (rests _ p h).symm
  apply depend (x:=p.1) (y:=p.2)
  apply active_tail hm hk
  apply Nat.le_floor
  rw [← one_div,le_div_iff₀ (by positivity)]
  rw [edge,within,add_zero,lt_div_iff₀
    (by have : 0 < k := by omega
        positivity)] at hp
  linarith

theorem far_part (hm : Monotone F) (hk : 33 ≤ k) (p : Plane) (hp : edge k < p.1) :
    mountain (increments (late k F)) p = Last.hill 0 p := by
  rw [← zero_design]
  apply depend (x:=p.1) (y:=p.2)
  apply silent hm k
  have hk' : 0 < k := by omega
  have hh := (positive hk').trans hp
  unfold cell
  apply (Nat.floor_lt (by positivity : 0 ≤ (4*p.1)⁻¹)).mpr
  rw [← one_div,div_lt_iff₀ (by positivity)]
  rw [edge,within,add_zero,div_lt_iff₀ (by positivity)] at hp
  linarith

theorem edge_limit : Tendsto edge atTop (𝓝 (0:ℝ)) := by
  have ht := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4))
  unfold edge within
  simp only [add_zero,one_div]
  exact ht

end Collection
end Detours
