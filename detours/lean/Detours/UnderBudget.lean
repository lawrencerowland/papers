import Detours.Selected

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {x y : ℕ → ℝ} {B : ℝ → ℝ} {f g : Plane → ℝ}

theorem near_enough (hB : Tendsto B (𝓝[>] 0) atTop) (x : ℕ → ℝ) (f : Plane → ℝ) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧
      ∀ n, ∀ δ ∈ Ioo (0:ℝ) (r n), ((n:ℝ)+1)*L f (400-x (n+1)) ≤ B δ := by
  have hh (n : ℕ) : ∃ a > (0:ℝ), ∀ δ ∈ Ioo (0:ℝ) a,
      ((n:ℝ)+1)*L f (400-x (n+1)) ≤ B δ := by
    obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hB.eventually (eventually_ge_atTop (((n:ℝ)+1)*L f (400-x (n+1)))))
    exact ⟨a,ha,fun _ hd => h hd⟩
  choose r hr he using hh
  exact ⟨r,hr,he⟩

theorem underneath (hB : Tendsto B (𝓝[>] 0) atTop) (hx : Levels x) (hy : Levels y)
    (hf : Admissible f) (hs : bestPass f = 400)
    (hg : Admissible g) (hp : bestPass g = 400)
    (hk : ∀ n d, crosses g (y n) d ↔ crosses f (x n) d)
    (ha : ∀ n ≥ 1, ∀ δ ∈ Ioc (0:ℝ) (400-y n), ((n:ℝ)+1)*L f (400-x (n+1)) ≤ B δ) :
    Tendsto (fun δ => L g δ / B δ) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a hb
    filter_upwards [hB.eventually (eventually_gt_atTop 0),
      (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin)] with d hd hd'
    exact hb.trans (div_pos (by linarith [Waves.Route.basic hg hd']) hd)
  intro c hc
  obtain ⟨k,hk'⟩ := exists_nat_gt (1/c)
  let m := max 1 k
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (hy.low m)),
    hB.eventually (eventually_gt_atTop 0)] with δ hd hb
  obtain ⟨n,hn,hn'⟩ := hy.covers
    ((hy.rise.monotone (Nat.zero_le m)).trans (show y m ≤ 400-δ by linarith [hd.2]))
    (sub_lt_self _ hd.1)
  have hnm : m ≤ n := by
    by_contra! he
    linarith [hy.rise.monotone (Nat.succ_le_of_lt he),hd.2]
  have hv := ha n ((le_max_left _ _).trans hnm) δ ⟨hd.1,by linarith⟩
  have ht := (hk (n+1) _).mpr ((budget_at hf hs (hx.low (n+1))).mpr le_rfl)
  have hw := (attained hg hd.1).2 _ (Water.Detour.lower ht (by rw [hp]; exact hn'.le))
  have hq : 1/c < (n:ℝ) := hk'.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hnm))
  have hq' : 1 < c*((n:ℝ)+1) := by linarith [(div_lt_iff₀ hc).mp hq]
  have hl : 0 < L f (400-x (n+1)) := by
    linarith [Waves.Route.basic hf (sub_pos.mpr (hx.low (n+1)))]
  rw [div_lt_iff₀ hb]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hv hc.le)
  rw [← mul_assoc]
  exact hw.trans_lt (lt_mul_of_one_lt_left hl hq')

end Jump
end Detours
