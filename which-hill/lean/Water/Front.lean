import Water.Climb

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
namespace Water.Down
open MountainPasses

/-! Maximise height on a connected component of a superlevel of u.
The same compact core works for every t. We use connectedness alone. -/

def core (Ω : Set ℂ) (f : ℂ → ℝ) (a : ℝ) := {x | x ∈ Ω ∧ a ≤ f x}
def both (Ω : Set ℂ) (f u : ℂ → ℝ) (a t : ℝ) :=
  {z | z ∈ core Ω f a ∧ t ≤ u z}

variable {Ω K : Set ℂ} {f u : ℂ → ℝ} {x z : ℂ} {a b t R : ℝ}

theorem compact_piece (hk : IsCompact K) (hx : x ∈ K) :
    IsCompact (connectedComponentIn K x) := by
  have hs := connectedComponentIn_subset K x
  apply hk.of_isClosed_subset _ hs
  apply isClosed_of_closure_subset
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hx)) (closure_minimal hs hk.isClosed)

structure Front (Ω : Set ℂ) (f u : ℂ → ℝ) (a t : ℝ) (x z : ℂ) : Prop where
  base : x ∈ both Ω f u a t
  above : a < f x
  member : z ∈ connectedComponentIn (both Ω f u a t) x
  highest : IsMaxOn f (connectedComponentIn (both Ω f u a t) x) z

theorem get_front (hf : Region Ω f) (hu : Dominated Ω f u) (hk : IsCompact (core Ω f a))
    (hx : x ∈ Ω) (ha : a < f x) (ht : t ≤ u x) : ∃ z, Front Ω f u a t x z := by
  have hv : both Ω f u a t ⊆ Ω := fun _ h => h.1.1
  have hs : IsCompact (both Ω f u a t) :=
    hk.of_isClosed_subset (hk.isClosed.isClosed_le continuousOn_const
      ((hu.continuous hf).mono (fun _ h => h.1))) (fun _ h => h.1)
  have he : x ∈ both Ω f u a t := ⟨⟨hx,ha.le⟩,ht⟩
  obtain ⟨z,hz,hm⟩ := (compact_piece hs he).exists_isMaxOn
    ⟨x,mem_connectedComponentIn he⟩
    (hf.smooth.continuousOn.mono ((connectedComponentIn_subset ..).trans hv))
  exact ⟨z,he,ha,hz,hm⟩

namespace Front
variable (H : Front Ω f u a t x z)
include H

theorem in_both : z ∈ both Ω f u a t := connectedComponentIn_subset _ _ H.member
theorem in_open : z ∈ Ω := H.in_both.1.1
theorem high : a < f z := H.above.trans_le (H.highest (mem_connectedComponentIn H.base))
theorem price : t ≤ u z := H.in_both.2

theorem extend {v : ℂ} (hv : v ∈ connectedComponentIn (both Ω f u a t) x)
    (hc : IsPreconnected K) (hk : v ∈ K) (hs : K ⊆ both Ω f u a t) :
    ∀ w ∈ K, f w ≤ f z := by
  intro w hw
  exact H.highest (by
    rw [connectedComponentIn_eq hv]
    exact hc.subset_connectedComponentIn hk hs hw)

theorem critical (hf : Region Ω f) (hu : Dominated Ω f u) : fderiv ℝ f z = 0 := by
  by_contra hn
  obtain ⟨w,hw,hg,hm⟩ := uphill hf H.in_open hn
  apply hg.not_ge
  refine H.extend H.member (convex_segment (𝕜 := ℝ) z w).isPreconnected
    (left_mem_segment ..) ?_ w (right_mem_segment ..)
  intro v hv
  have hh := ray_front hw hm.monotoneOn hu hv
  exact ⟨⟨hw hv,H.high.le.trans hh.1⟩,H.price.trans hh.2⟩

theorem nbhd (hf : Region Ω f) (hu : Dominated Ω f u) (hb : b < u z) :
    {w | w ∈ Ω ∧ a < f w ∧ b < u w} ∈ 𝓝 z := by
  have hh := hf.opened.mem_nhds H.in_open
  exact inter_mem hh (inter_mem
    ((hf.smooth.continuousOn.continuousAt hh).preimage_mem_nhds (Ioi_mem_nhds H.high))
    (((hu.continuous hf).continuousAt hh).preimage_mem_nhds (Ioi_mem_nhds hb)))

theorem at_level (hf : Region Ω f) (hu : Dominated Ω f u)
    (hm : ∀ w ∈ Ω, IsLocalMax f w → u w ≤ b) (hb : b < t) : u z = t := by
  apply H.price.antisymm'
  by_contra! hh
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (H.nbhd hf hu hh)
  apply hb.not_ge
  apply le_trans H.price
  apply hm z H.in_open
  have ha : ∀ w ∈ ball z r, f w ≤ f z := H.extend H.member
    (convex_ball _ _).isPreconnected (mem_ball_self hr)
    (fun _ hw => ⟨⟨(hs hw).1,(hs hw).2.1.le⟩,(hs hw).2.2.le⟩)
  exact (eventually_mem_set.mpr (ball_mem_nhds z hr)).mono ha

theorem outward (hr : 0 < R) (hR : R ≤ dist x z) :
    ∃ v ∈ sphere z R, v ∈ connectedComponentIn (both Ω f u a t) x := by
  have he := isPreconnected_connectedComponentIn.intermediate_value H.member
    (mem_connectedComponentIn H.base)
    (show ContinuousOn (fun w => dist w z) _ from (continuous_id.dist continuous_const).continuousOn)
  obtain ⟨v,hv,h⟩ := he (show R ∈ Icc (dist z z) (dist x z) by rw [dist_self];exact ⟨hr.le,hR⟩)
  exact ⟨v,h,hv⟩

theorem around (hf : Region Ω f) (hu : Dominated Ω f u)
    (hm : ∀ w ∈ Ω, IsLocalMax f w → u w ≤ b) (hr : 0 < R) (hR : R ≤ dist x z)
    (hs : closedBall z R ⊆ {w | w ∈ Ω ∧ a < f w ∧ b < u w}) :
    ∃ v ∈ sphere z R, u v = t := by
  have hΩ : closedBall z R ⊆ Ω := fun _ hw => (hs hw).1
  have hsp := isPreconnected_sphere
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex];norm_num) z R
  obtain ⟨v,hv,hk⟩ := H.outward hr hR
  have hv' := (connectedComponentIn_subset _ _ hk).2
  have hlow : ∃ w ∈ sphere z R, u w ≤ t := by
    by_contra! hh
    have ht : sphere z R ⊆ both Ω f u a t := fun w hw => by
      have ha := hs (sphere_subset_closedBall hw)
      exact ⟨⟨ha.1,ha.2.1.le⟩,(hh w hw).le⟩
    have htop := H.extend hk hsp hv ht
    obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall z R).exists_isMaxOn
      ⟨z,mem_closedBall_self hr.le⟩ (hf.smooth.continuousOn.mono hΩ)
    have hmiddle (p : ℂ) (hp : p ∈ ball z R) (he : IsMaxOn f (closedBall z R) p) : False :=
      (hs (ball_subset_closedBall hp)).2.2.not_ge
        (hm p (hΩ (ball_subset_closedBall hp)) (he.isLocalMax
          (mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall)))
    rcases (mem_closedBall.mp hy).eq_or_lt with he | he
    · exact hmiddle z (mem_ball_self hr) (fun _ hw => (hmax hw).trans (htop y he))
    exact hmiddle y he hmax
  obtain ⟨w,hw,hl⟩ := hlow
  obtain ⟨p,hp,he⟩ := hsp.intermediate_value hw hv
    ((hu.continuous hf).mono (sphere_subset_closedBall.trans hΩ))
      (show t ∈ Icc (u w) (u v) from ⟨hl,hv'⟩)
  exact ⟨p,hp,he⟩

theorem circles (hf : Region Ω f) (hu : Dominated Ω f u)
    (hm : ∀ w ∈ Ω, IsLocalMax f w → u w ≤ b) (hb : b < t) (ht : t < u x) :
    ∃ R ∈ Ioc (0:ℝ) 1, closedBall z R ⊆ core Ω f a ∧
      ∀ r ∈ Ioo (0:ℝ) R, ∃ y ∈ sphere z r, u y = t := by
  have he := H.at_level hf hu hm hb
  have hd : 0 < dist x z := dist_pos.mpr (fun h => ht.ne (by rw [h,he]))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (H.nbhd hf hu (hb.trans_eq he.symm))
  let r₀ := min (dist x z) (min 1 r)
  have hr' : r₀ ≤ r := (min_le_right ..).trans (min_le_right ..)
  refine ⟨r₀,⟨lt_min hd (lt_min zero_lt_one hr),(min_le_right ..).trans (min_le_left ..)⟩,?_,?_⟩
  · intro y hy
    have hh := hs (closedBall_subset_closedBall hr' hy)
    exact ⟨hh.1,hh.2.1.le⟩
  intro d hh
  exact H.around hf hu hm hh.1 (hh.2.le.trans (min_le_left ..))
    ((closedBall_subset_closedBall (hh.2.le.trans hr')).trans hs)

end Front
end Water.Down
