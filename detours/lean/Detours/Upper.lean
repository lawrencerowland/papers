import Detours.Strip

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Water.Last Water.Wrap Water.Spiral
namespace Route

local notation "S" => Real.smoothTransition
variable {δ x y : ℝ} {n : ℕ} {N : Plan}

def total (N : Plan) (k n : ℕ) : ℝ := ∑ j ∈ Finset.Ico k n, (N j:ℝ)

theorem add_strip (N : Plan) {k n : ℕ} (hkn : k ≤ n) :
    total N k (n+1) = total N k n + N n := Finset.sum_Ico_succ_top hkn _

theorem to_edge (N : Plan) (hn : 16 ≤ n) (hd : 0 ≤ δ) :
    Nonempty (Trip (high N δ) (edge n,0) (1/64,0)
      (cost (edge 16)-cost (edge n)+6*total N 16 n)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have ht := finish N hd
    have he : (1/64,0) ∈ high N δ := ht.some.start ▸ ht.some.inside 0
    have hz : total N 16 16 = 0 := by simp [total]
    rw [hz,mul_zero,add_zero,sub_self,show edge 16 = 1/64 by norm_num [edge,within]]
    exact ⟨rest he le_rfl⟩
  | succ k hk ih =>
    rw [add_strip N hk,show
      cost (edge 16)-cost (edge (k+1)) + 6*(total N 16 k + (N k:ℝ)) =
      (cost (edge k)-cost (edge (k+1)) + 6*N k) +
        (cost (edge 16)-cost (edge k)+6*total N 16 k) by ring]
    exact ⟨(one_strip N hk hd).some.join ih.some⟩

theorem slack_pos (hn : 0 < n) : 0 < slack n :=
  mul_pos (by norm_num) (smoothTransition.pos_of_pos (half_pos (positive hn)))

theorem entry (N : Plan) (hn : 16 ≤ n) (hd : slack n ≤ δ) :
    Nonempty (Trip (high N δ) (0,0) (edge n,0) (edge n)) := by
  have hp := (positive (show 0 < n by omega)).le
  have he : edge n ≤ 1/64 := by
    apply (earlier (show 0 < 16 by norm_num) hn).trans
    norm_num [edge,within]
  have hi (t : ℝ) (ht : t ∈ Icc 0 (edge n)) : (t,0) ∈ high N δ := by
    have hh : t ∈ Icc (0:ℝ) (1/64) := ⟨ht.1,ht.2.trans he⟩
    rw [← core (by norm_num : |(0:ℝ)| ≤ 1/8) hh]
    have hm : t ∈ strip := ⟨by linarith [ht.1],by linarith [hh.2]⟩
    refine stands (in_square (by norm_num [strip]) hm) ?_
    change 400 - δ ≤ raw (line N t) (0,t)
    rw [right_side _ _ ht.1,taper_full (by norm_num : |(0:ℝ)| ≤ 8/5),one_mul,
      ground_right ht.1]
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (extra_nonneg hm) (bump_bound _).1))
    have ht' := smoothTransition.monotone (by linarith [ht.2] : t/2 ≤ edge n/2)
    unfold slack at hd
    linarith
  have ht := Water.Detour.clock (γ := fun t => (t,0)) (v := fun t => t) hp hi
    continuousOn_id (by
      intro s hs t ht h
      simp only [span,sub_self,abs_zero,add_zero,abs_of_nonpos (sub_nonpos.mpr h)]
      linarith)
  simpa using ht

theorem upper (ha : Slow (frequency N)) (hn : 16 ≤ n) (hd : slack n ≤ δ) :
    L (mountain N) δ ≤ 265+6*total N 16 n := by
  have hp := (slack_pos (show 0 < n by omega)).trans_le hd
  have hw := built ha
  have hv := (attained (valid_land hw) hp).2
  rw [summit_pass hw] at hv
  have ht := (((start N hp.le).some.join (entry N hn hd).some).join
    (to_edge N hn hp.le).some).join (finish N hp.le).some
  apply hv _ (slow ht ?_)
  have he : cost (edge 16) ≤ 1 := by
    unfold cost
    have hz : edge 16 = 1/64 := by norm_num [edge,within]
    linarith [smoothTransition.le_one (128*edge 16-1)]
  have he' : edge n ≤ cost (edge n) := by
    unfold cost
    exact le_add_of_nonneg_right (div_nonneg (smoothTransition.nonneg _) (by norm_num))
  linarith

end Route
end Waves
end Detours
