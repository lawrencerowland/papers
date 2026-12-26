import Detours.Starts

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

variable {u : ℕ → ℝ → ℝ} {T : ℕ → ℝ} {s t : ℝ} {i j k : ℕ}

theorem Starts.final_term (H : Starts u T) (hk : T k ≤ t) :
    ∃ j ≥ k, T j ≤ t ∧ ∀ i > j, t ≤ T i := by
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have hb {i : ℕ} (hi : T i ≤ t) : i ≤ N :=
    Nat.cast_le (α:=ℝ) |>.mp (by linarith [H.delay i])
  let p (i : ℕ) := T i ≤ t
  refine ⟨Nat.findGreatest p N,Nat.le_findGreatest (hb hk) hk,
    Nat.findGreatest_spec (P:=p) (hb hk) hk,?_⟩
  intro i hi
  by_contra! he
  exact hi.not_ge (Nat.le_findGreatest (hb he.le) he.le)

theorem Starts.upper (H : Starts u T) (hk : T k ≤ t) :
    pace u T t ≤ √t + 1/((k:ℝ)+1)*t := by
  obtain ⟨j,hj,hb,hr⟩ := H.final_term hk
  unfold pace
  rw [tsum_eq_sum (s:=Finset.range (j+1)) (fun i hi => H.unused
    (hr i (show j < i by rw [Finset.mem_range] at hi;omega)))]
  apply add_le_add le_rfl
  refine le_trans ?_ ((H.budget j t hb).trans ?_)
  · apply Finset.sum_le_sum
    intro i _
    exact max_le (sub_le_self _ ((sums H.data i).nonneg _)) ((sums H.data i).nonneg _)
  have ht : 0 ≤ t := by linarith [H.delay k]
  exact mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity) (by gcongr)) ht

theorem Starts.small (H : Starts u T) : sublinear (pace u T) := by
  intro c hc
  obtain ⟨k,hk⟩ := exists_nat_gt (2/c)
  have hb : 1/((k:ℝ)+1) ≤ c/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hc).mp hk]
  filter_upwards [eventually_ge_atTop (T k),eventually_ge_atTop ((2/c)^2)] with t ht he
  have hp : 0 ≤ t := by linarith [H.delay k]
  have hs : 2/c ≤ √t := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2/c)]
    exact Real.sqrt_le_sqrt he
  have hs' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hs) (Real.sqrt_nonneg t)
  have hf := mul_le_mul_of_nonneg_right hb hp
  apply (H.upper ht).trans
  rw [mul_right_comm _ c,← sq,Real.sq_sqrt hp] at hs'
  linarith

theorem Starts.cost (H : Starts u T) (hij : i ≤ j) (hs : T j ≤ s) (ht : s ≤ t) :
    ((j:ℝ)+1)*(u i t - u i s) ≤ pace u T t - pace u T s := by
  obtain ⟨k,hk⟩ := exists_nat_gt t
  have hj : j ∈ Finset.range k :=
    Finset.mem_range.mpr (Nat.cast_lt (α:=ℝ) |>.mp (by linarith [H.delay j]))
  rw [H.initial hk.le,H.initial (ht.trans hk.le),add_sub_add_comm,← Finset.sum_sub_distrib]
  refine le_trans ?_ (le_add_of_nonneg_left (sub_nonneg.mpr (Real.sqrt_le_sqrt ht)))
  refine le_trans ?_ (Finset.single_le_sum (f:=fun l => term u T l t - term u T l s)
      (fun l _ => sub_nonneg.mpr (H.rise ht l)) hj)
  change _ ≤ term u T j t - term u T j s
  rw [term,term,max_eq_left (sub_nonneg.mpr ((sums H.data j).mono (hs.trans ht))),
    max_eq_left (sub_nonneg.mpr ((sums H.data j).mono hs)),sub_sub_sub_cancel_right,
    batch,batch,← mul_sub,← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.single_le_sum (f:=fun l => u l t - u l s)
    (fun l _ => sub_nonneg.mpr ((H.data l).mono ht))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))

end Collection
end Detours
