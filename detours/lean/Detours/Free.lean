import Detours.Packed

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {f : Plane → ℝ} {s r : ℝ} {p : Plane}

theorem finite_contacts (hf : Admissible f) (hs : 0 < s)
    (h : s ∉ MountainPasses.exceptional (law f)) :
    (critical f s).Finite := by
  by_contra hinf
  apply h
  apply exceptional_of hf
  let e := Set.Infinite.natEmbedding (critical f s) hinf
  let x := fun i => (e i).val
  have hx (i : ℕ) : x i ∈ critical f s := (e i).property
  intro N
  have hu : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ i ∈ Finset.range N, ball (x i) u ⊆ frame := by
    rw [eventually_all_finset]
    intro i _
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp inner_open (x i) (internal hf hs (hx i))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with u hu
    exact (ball_subset_ball (show u < r from hu).le).trans (hb.trans inner_sub)
  have hv : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
      i < j → 2*u ≤ dist (x i) (x j) := by
    simp only [eventually_all_finset]
    intro i _ j _
    by_cases hij : i < j
    · have hd : 0 < dist (x i) (x j) := dist_pos.mpr (fun he =>
        hij.ne (e.injective (Subtype.ext he)))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hd))] with u hu
      exact fun _ => by linarith [show u < dist (x i) (x j)/2 from hu]
    exact Eventually.of_forall (fun _ h' => (hij h').elim)
  filter_upwards [self_mem_nhdsWithin, hu, hv] with u hp ht he
  have hp' : 0 < u := hp
  refine ⟨x,?_,?_⟩
  · intro i hi
    exact ⟨(hx i).2.1,(hx i).1,(ball_subset_ball (radius hp' i).2).trans (ht i hi),
      x i,hx i,by rw [dist_self];exact mul_nonneg (pos_a _).le hp'.le⟩
  intro i hi j hj hij
  linarith [(radius hp' i).2,(radius hp' j).2,he i hi j hj hij]

/-- Arbitrarily small perimeters entirely missing the level. -/
theorem clear (hf : Admissible f) (hs : 0 < s) (hc : p ∈ critical f s)
    (h : s ∉ MountainPasses.exceptional (law f)) (hr : 0 < r) :
    ∃ d ∈ Ioo 0 r, sphere p d ⊆ frame ∧ ∀ x ∈ sphere p d, f x ≠ s := by
  obtain ⟨b,hb,hU⟩ := Metric.isOpen_iff.mp inner_open p (internal hf hs hc)
  have hh := lt_min hr hb
  by_contra! hd
  have pick (d : ℝ) (he : d ∈ Ioo 0 (min r b)) : ∃ x, dist x p = d ∧ f x = s := by
    have hsph : sphere p d ⊆ frame := by
      exact (sphere_subset_closedBall.trans
        (closedBall_subset_ball (he.2.trans_le (min_le_right _ _)))).trans (hU.trans inner_sub)
    obtain ⟨x,hx,hx'⟩ := hd d ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ hsph
    exact ⟨x,hx,hx'⟩
  apply h
  apply exceptional_of hf
  intro N
  have ha : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ i ∈ Finset.range N, (a i+1)*u < min r b := by
    rw [eventually_all_finset]
    intro i _
    have hp : 0 < a i+1 := by linarith [pos_a i]
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (div_pos hh hp))] with u hu
    rw [mul_comm]
    exact (lt_div_iff₀ hp).mp hu
  filter_upwards [self_mem_nhdsWithin,ha] with u hu ht
  have hu' : 0 < u := hu
  have hw (i : ℕ) : ∃ x, i ∈ Finset.range N → dist x p = a i*u ∧ f x = s := by
    by_cases hi : i ∈ Finset.range N
    · obtain ⟨x,hx⟩ := pick (a i*u) ⟨mul_pos (pos_a _) hu',by linarith [ht i hi]⟩
      exact ⟨x,fun _ => hx⟩
    exact ⟨p,fun j => (hi j).elim⟩
  choose x hx using hw
  refine ⟨x,?_,?_⟩
  · intro i hi
    have hsub : ball (x i) (rad u i) ⊆ frame := by
      refine Subset.trans (ball_subset_ball' ?_) (hU.trans inner_sub)
      rw [(hx i hi).1]
      linarith [(radius hu' i).2,ht i hi,min_le_right r b]
    exact ⟨(hx i hi).2,hsub (mem_ball_self (radius hu' i).1),hsub,p,hc,(hx i hi).1.le⟩
  intro i hi j hj hij
  linarith [separate hu' hij,dist_triangle (x j) (x i) p,dist_comm (x i) (x j),
    (hx i hi).1,(hx j hj).1]

end Jump
end Detours
