import Detours.Squares
import Detours.Scales

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

open MountainPasses

/-- Level contacts near critical points, with disjoint test squares. -/
def packed (f : Plane → ℝ) (s : ℝ) (N : ℕ) (u : ℝ) :=
  ∃ x : ℕ → Plane, (∀ i ∈ Finset.range N,
    f (x i) = s ∧ x i ∈ frame ∧ ball (x i) (rad u i) ⊆ frame ∧
    ∃ p ∈ critical f s, dist (x i) p ≤ a i * u) ∧
    ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i < j →
      rad u i + rad u j ≤ dist (x i) (x j)

variable {f : Plane → ℝ} {s u K : ℝ} {N : ℕ}

theorem near (hf : Admissible f) (hk : 0 < K) (hK : slopeBound f K)
    (hu : 0 < u) {p q : Plane} (i : ℕ) (hc : p ∈ critical f s) (he : f q = s)
    (hq : q ∈ frame) (hs : ball q (rad u i) ⊆ frame)
    (hd : dist q p ≤ a i*u) :
    ball q (rad u i) ⊆ f ⁻¹' ball s (K*u^2) ∩ frame := by
  intro x hx
  have ht := mem_ball.mp hx
  have hw : u ≤ a i * u := le_mul_of_one_le_left hu.le (one_a i)
  have hm : dist x p ≤ 2*(a i*u) := by
    linarith [dist_triangle x q p,(radius hu i).2]
  have hr : dist q p ≤ 2*(a i*u) := by linarith
  refine ⟨?_,hs hx⟩
  rw [mem_preimage,mem_ball,Real.dist_eq,← he]
  apply lt_of_le_of_lt (growth hf hk hK hc hq (hs hx) hr hm)
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left ht (by have := pos_a i;positivity))
  rw [rad,← mul_div_assoc,div_le_iff₀ (by have := pos_a i;positivity)]
  have hi := pos_a i
  nlinarith [show 0 < K*a i*u^2 from by positivity]

theorem disjoint {x : ℕ → Plane}
    (hs : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i < j →
      rad u i + rad u j ≤ dist (x i) (x j)) :
    (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (fun i => ball (x i) (rad u i)) := by
  intro i hi j hj hn
  refine Metric.ball_disjoint_ball ?_
  rcases lt_or_gt_of_ne hn with h|h
  · exact hs i hi j hj h
  rw [dist_comm,add_comm]
  exact hs j hj i hi h

theorem assessed (hf : Admissible f) (hk : 0 < K) (hK : slopeBound f K)
    (hu : 0 < u) (h : packed f s N u) :
    u^2/16 * ∑ i ∈ Finset.range N, 1/((i:ℝ)+1) ≤ (law f).real (ball s (K*u^2)) := by
  obtain ⟨x,hx,hh⟩ := h
  have hc : (⋃ i ∈ Finset.range N, ball (x i) (rad u i)) ⊆ f ⁻¹' ball s (K*u^2) ∩ frame := by
    apply iUnion₂_subset
    intro i hi
    obtain ⟨he,hq,hs,p,hp,hd⟩ := hx i hi
    exact near hf hk hK hu i hp he hq hs hd
  rw [ground_area hf]
  have ha := measureReal_mono (μ := volume) hc
    (measure_ne_top_of_subset (inter_subset_right) frame_compact.measure_lt_top.ne)
  rw [measureReal_biUnion_finset (disjoint hh) (fun _ _ => measurableSet_ball)
    (fun i _ => measure_ball_ne_top),Finset.mul_sum] at *
  simpa only [fun i => square_area (x i) (radius hu i).1,price] using ha

theorem exceptional_of (hf : Admissible f) (s : ℝ)
    (h : ∀ N, ∀ᶠ u : ℝ in 𝓝[>] 0, packed f s N u) :
    s ∈ MountainPasses.exceptional (law f) := by
  obtain ⟨K,hk,hK⟩ := slope hf
  apply Filter.tendsto_atTop.2
  intro b
  obtain ⟨N,hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop (32*K*b))).exists
  have ht : Tendsto (fun r : ℝ => √(r/K)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_div,Real.sqrt_zero] using
        ((tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).div_const K).sqrt
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Real.sqrt_pos.2 (div_pos hr hk)
  filter_upwards [self_mem_nhdsWithin, ht.eventually (h N)] with r hr hu
  have hr' : 0 < r := hr
  have hem := assessed hf hk hK (show 0 < √(r/K) by positivity) hu
  rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hk.ne'] at hem
  rw [density,le_div_iff₀ (by positivity)]
  apply le_trans _ hem
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ r/K/16))
  field_simp
  linarith

end Jump
end Detours
