import Detours.Thin

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {η K s u : ℝ} {N i : ℕ} {f : Plane → ℝ} {p q : Plane}

def mark (f : Plane → ℝ) (s u : ℝ) (i : ℕ) (q : Plane) :=
  f q ∈ Icc s (s+u^2) ∧ ∃ p ∈ bad f s u, dist q p ≤ a i*u

theorem Scale.around (H : Control f K) (h : Scale (law f) K s η N u)
    (hs : s ∈ Ioo (200:ℝ) 400) (hi : i ∈ Finset.range N) (hf : mark f s u i q) :
    ball q (rad u i) ⊆ f ⁻¹' ball s (2*K*u^2) ∩ frame := by
  obtain ⟨he,p,hp,hd⟩ := hf
  intro x hx
  have ht := mem_ball.mp hx
  have hv := (radius h.lo i).2
  have h₀ := mul_le_mul_of_nonneg_right (one_a i) h.lo.le
  have hw : dist x p ≤ a i*u+u := by linarith [dist_triangle x q p]
  have hn := h.smaller H hs hi hp hw
  have hq := h.smaller H hs hi hp (hd.trans (le_add_of_nonneg_right h.lo.le))
  have ha := (H.growth h.lo i hp hq hn (by linarith [h.lo]) (by linarith)).trans
    (mul_le_mul_of_nonneg_left ht.le
      (by have := pos_a i;have := H.pos;have := h.lo;positivity))
  have hb : 4*K*(a i*u)*rad u i = K*u^2/2 := by
    rw [rad]
    have : a i ≠ 0 := (pos_a i).ne'
    field_simp
    ring
  rw [hb] at ha
  refine ⟨?_,hn⟩
  rw [mem_preimage,mem_ball,Real.dist_eq]
  rw [abs_le] at ha
  have hz := mul_le_mul_of_nonneg_right H.big (sq_nonneg u)
  have hu := sq_pos_of_pos h.lo
  rw [abs_lt]
  constructor <;> linarith [he.1,he.2]

theorem Scale.too_many (H : Control f K) (h : Scale (law f) K s η N u)
    (hs : s ∈ Ioo (200:ℝ) 400) (x : ℕ → Plane)
    (hx : ∀ i ∈ Finset.range N, mark f s u i (x i))
    (hh : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i < j →
      rad u i + rad u j ≤ dist (x i) (x j)) : False := by
  apply h.thin.not_ge
  have hc : (⋃ i ∈ Finset.range N, ball (x i) (rad u i)) ⊆ f ⁻¹' ball s (2*K*u^2) ∩ frame :=
    iUnion₂_subset (fun i hi => h.around H hs hi (hx i hi))
  rw [ground_area H.hill]
  have ha := measureReal_mono (μ := volume) hc
    (measure_ne_top_of_subset (inter_subset_right) frame_compact.measure_lt_top.ne)
  rw [measureReal_biUnion_finset (disjoint hh) (fun _ _ => measurableSet_ball)
    (fun i _ => measure_ball_ne_top),Finset.mul_sum] at *
  simpa only [fun i => square_area (x i) (radius h.lo i).1,price] using ha

theorem Scale.circle (H : Control f K) (h : Scale (law f) K s η N u)
    (hs : s ∈ Ioo (200:ℝ) 400) (hp : p ∈ bad f s u) :
    ∃ r ∈ Icc u (a N*u), sphere p r ⊆ frame ∧ ∀ q ∈ sphere p r, f q ∉ Icc s (s+u^2) := by
  by_contra! hc
  have hw (i : ℕ) : ∃ x, i ∈ Finset.range N → dist x p = a i*u ∧ f x ∈ Icc s (s+u^2) := by
    by_cases hi : i ∈ Finset.range N
    · have hb : a i*u ∈ Icc u (a N*u) :=
        ⟨le_mul_of_one_le_left h.lo.le (one_a i),mul_le_mul_of_nonneg_right (size_le hi) h.lo.le⟩
      have hg : sphere p (a i*u) ⊆ frame := by
        intro x hx
        exact h.smaller H hs hi hp
          ((mem_sphere.mp hx).le.trans (le_add_of_nonneg_right h.lo.le))
      obtain ⟨x,hx,hb'⟩ := hc _ hb hg
      exact ⟨x,fun _ => ⟨hx,hb'⟩⟩
    exact ⟨p,fun j => (hi j).elim⟩
  choose x hx using hw
  apply h.too_many H hs x
  · exact fun i hi => ⟨(hx i hi).2,p,hp,(hx i hi).1.le⟩
  intro i hi j hj hij
  linarith [separate h.lo hij, (hx i hi).1,(hx j hj).1,
    dist_triangle (x j) (x i) p,dist_comm (x i) (x j)]

theorem Scale.crowd (H : Control f K) (h : Scale (law f) K s η N u)
    (hs : s ∈ Ioo (200:ℝ) 400) (x : ℕ → Plane)
    (hx : ∀ i < N, x i ∈ bad f s u) (hd : ∀ i < N, ∀ j < i, u ≤ dist (x i) (x j)) : False := by
  apply h.too_many H hs x
  · intro i hi
    have hh := hx i (Finset.mem_range.mp hi)
    exact ⟨⟨hh.1.2,hh.2.1⟩,x i,hh,by rw [dist_self];exact mul_nonneg (pos_a _).le h.lo.le⟩
  intro i _ j hj hij
  have hb (m : ℕ) : rad u m ≤ u/2 := by
    rw [rad]
    exact div_le_div_of_nonneg_left h.lo.le (by norm_num) (by linarith [one_a m])
  rw [dist_comm]
  linarith [hd j (Finset.mem_range.mp hj) i hij,hb i,hb j]

end Jump
end Detours
