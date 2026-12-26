import Detours.Uniform

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

open MountainPasses

structure Scale (μ : Measure ℝ) (K s η : ℝ) (N : ℕ) (u : ℝ) : Prop where
  lo : 0 < u
  hi : u < 1
  room : K*(a N*u+u) < 1
  cost : N * (8*(a N*u)) ≤ η
  thin : μ.real (ball s (2*K*u^2)) <
    u^2/16 * ∑ i ∈ Finset.range N, 1/((i:ℝ)+1)

variable {μ : Measure ℝ} {K s η u : ℝ} {N i : ℕ} {f : Plane → ℝ} {p : Plane}

theorem choose_scale (hs : s ∉ exceptional μ) (hk : 0 < K) (he : 0 < η) :
    ∃ N u, Scale μ K s η N u := by
  by_contra! h
  apply hs
  apply Filter.tendsto_atTop.2
  intro b
  obtain ⟨m,hm⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop (32*(2*K)*b))).exists
  have ht : Tendsto (fun r : ℝ => √(r/(2*K))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_div,Real.sqrt_zero] using
        ((tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).div_const
          (2*K)).sqrt
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Real.sqrt_pos.2 (div_pos hr (by positivity))
  have aux : ∀ᶠ v : ℝ in 𝓝[>] 0, μ.real (ball s (2*K*v^2)) ≥
      v^2/16 * ∑ i ∈ Finset.range m, 1/((i:ℝ)+1) := by
    have h₀ : Tendsto (fun v : ℝ => K*(a m*v+v)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun v : ℝ => K*(a m*v+v)) by fun_prop).continuousWithinAt
        (s:=Ioi 0) (x:=0) |>.tendsto
    have h₁ : Tendsto (fun v : ℝ => m*(8*(a m*v))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun v : ℝ => m*(8*(a m*v))) by fun_prop).continuousWithinAt
        (s:=Ioi 0) (x:=0) |>.tendsto
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1),
      h₀.eventually (gt_mem_nhds zero_lt_one), h₁.eventually (gt_mem_nhds he)]
      with v hv hv₀ hv₁
    exact le_of_not_gt (fun hc => h m v ⟨hv.1,hv.2,hv₀,le_of_lt hv₁,hc⟩)
  filter_upwards [self_mem_nhdsWithin,ht.eventually aux] with r hr hh
  have hr' : 0 < r := hr
  rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)] at hh
  rw [density,le_div_iff₀ (by positivity)]
  apply le_trans _ hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ r/(2*K)/16))
  field_simp
  linarith

theorem size_le (hi : i ∈ Finset.range N) : a i ≤ a N := by
  exact Real.sqrt_le_sqrt (add_le_add_right (Nat.cast_le.mpr (Finset.mem_range.mp hi).le) 1)

theorem Scale.smaller (H : Control f K) (h : Scale μ K s η N u)
    (hs : s ∈ Ioo (200:ℝ) 400) (hi : i ∈ Finset.range N) (hp : p ∈ bad f s u)
    {q : Plane} (hd : dist q p ≤ a i * u + u) : q ∈ frame := by
  apply H.margin _ ⟨hp.1.1,hs.1.le.trans hp.1.2⟩
  apply lt_of_le_of_lt _ h.room
  exact mul_le_mul_of_nonneg_left
    (hd.trans (add_le_add_right (mul_le_mul_of_nonneg_right (size_le hi) h.lo.le) _)) H.pos.le

theorem Scale.ends (H : Control f K) (h : Scale μ K s η N u)
    (hs : s ∈ Ioo (200:ℝ) 400) (hp : p ∈ bad f s u) :
    a N*u < dist P p ∧ a N*u < dist Q p := by
  have ha : K*(a N*u) < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h.lo.le) H.pos.le) h.room
  have hm : f p < 401 := by nlinarith [h.hi,h.lo,hp.2.1,hs.2]
  have aux (x : Plane) (hx : x ∈ frame) (hy : f x = 800) : a N*u < dist x p := by
    apply lt_of_mul_lt_mul_left _ H.pos.le
    have hz := (le_abs_self _).trans (H.lip hx hp.1.1)
    linarith
  exact ⟨aux P (by norm_num [P,frame]) H.hill.left,aux Q (by norm_num [Q,frame]) H.hill.right⟩

end Jump
end Detours
