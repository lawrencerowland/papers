import Climb.Peak
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
namespace Climb


variable {x y a r : ℝ} {i j : Bool}

theorem around_bank (h : 0 ≤ loss x) : x ∈ Ioo (-1.6:ℝ) 1.5 := by
  constructor
  · exact lt_of_not_ge fun k => by linarith [loss_edge (Or.inl k)]
  exact lt_of_not_ge fun k => by linarith [loss_edge (Or.inr k)]

theorem bank_excluded (hz : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (hill i) frame (x,y))
    (h : 0 ≤ loss x) (hk : ∀ t, raw i t y = bank t) : False := by
  have hc : Tendsto (fun t : ℝ => (t,y)) (𝓝 x) (𝓝 (x,y)) :=
    (show Continuous (fun t : ℝ => (t,y)) by fun_prop).continuousAt
  have he : ∀ᶠ s in 𝓝 x, s ∈ Ioo (-1.6:ℝ) 1.5 :=
    isOpen_Ioo.mem_nhds (around_bank h)
  have hel : ∀ s ∈ Ioo (-1.6:ℝ) 1.5, edge s = 1 := fun _ k =>
    edge_one (abs_le.mpr ⟨k.1.le,by linarith [k.2]⟩)
  have hu := ((hc.eventually (local_bound hz hm)).and he).filter_mono
    (nhdsWithin_le_nhds (s := Ioi x))
  obtain ⟨s,⟨hs,ht⟩,hx⟩ := (hu.and (show ∀ᶠ s in 𝓝[>] x, x < s from self_mem_nhdsWithin)).exists
  simp only [hill,hel s ht,hel x (around_bank h),hk,one_mul,bank] at hs
  linarith

theorem flat_deriv (hr : 0.15 ≤ r) (h : loss x = 0)
    (hm : ∀ᶠ s in 𝓝 x, edge s * trench j s r ≤ bank x) :
    0.01 - (1 - ramp 0.15 0.4 r) * deriv loss x = 0 := by
  have he : ∀ᶠ s in 𝓝 x, s ∈ Ioo (-1.6:ℝ) 1.5 :=
    isOpen_Ioo.mem_nhds (around_bank h.ge)
  have hl : ∀ᶠ s in 𝓝 x, loss s < 11 :=
    loss_smooth.continuous.continuousAt.eventually (gt_mem_nhds (by linarith))
  have hh : IsLocalMax (fun s => bank s - (1 - ramp 0.15 0.4 r) * loss s) x := by
    change ∀ᶠ s in 𝓝 x, bank s - (1 - ramp 0.15 0.4 r) * loss s ≤
      bank x - (1 - ramp 0.15 0.4 r) * loss x
    filter_upwards [he,hl,hm] with s hs ht hm'
    have hk : cut j s = 0 := by
      by_contra hn
      have hp := cut_places hn
      exact ht.not_ge (loss_high ⟨by linarith [hp.1],by linarith [hp.2]⟩)
    rw [h]
    rw [edge_one (abs_le.mpr ⟨hs.1.le,by linarith [hs.2]⟩),one_mul,trench_after j s hr,
      hk,Paired.segment,bed] at hm'
    linarith
  have hd : HasDerivAt bank 0.01 x := by
    simpa only [bank,mul_one] using (((hasDerivAt_id' x).const_mul (0.01:ℝ)).const_add (799.8:ℝ))
  exact hh.hasDerivAt_eq_zero (hd.sub (((loss_smooth.differentiable (by simp)) x).hasDerivAt.const_mul _))

theorem flat_excluded (hz : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (hill i) frame (x,y))
    (h : loss x = 0) (hr : y-a ∈ Ico (0.15:ℝ) 0.4)
    (hk : ∀ s t, t-a ∈ Icc (0.15:ℝ) 0.4 → raw i s t = trench j s (t-a)) : False := by
  have hh : hill i (x,y) = bank x := by
    have he := around_bank h.ge
    simp only [hill,edge_one (abs_le.mpr ⟨he.1.le,by linarith [he.2]⟩),
      hk x y ⟨hr.1,hr.2.le⟩,trench_flat j h hr.1,one_mul]
  have he := local_bound hz hm
  rw [hh] at he
  rw [nhds_prod_eq] at he
  obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp he
  have H : ∀ z ∈ t, z-a ∈ Icc (0.15:ℝ) 0.4 →
      0.01 - (1 - ramp 0.15 0.4 (z-a)) * deriv loss x = 0 := by
    intro z hz' hza
    apply flat_deriv (j := j) hza.1 h
    filter_upwards [hs] with v hv
    have hh' : hill i (v,z) ≤ bank x := hst (show (v,z) ∈ s ×ˢ t from ⟨hv,hz'⟩)
    simpa only [hill,hk v z hza] using hh'
  have hc : ∀ᶠ z in 𝓝[>] y, z ∈ Ioo y (a+0.4) :=
    Ioo_mem_nhdsGT (by linarith [hr.2])
  obtain ⟨z,hz',hlt⟩ := ((show ∀ᶠ z in 𝓝[>] y, z ∈ t from mem_nhdsWithin_of_mem_nhds ht).and hc).exists
  have hy' : y-a ∈ Icc (0.15:ℝ) 0.4 := ⟨hr.1,hr.2.le⟩
  have hz'' : z-a ∈ Icc (0.15:ℝ) 0.4 := ⟨by linarith [hr.1,hlt.1],by linarith [hlt.2]⟩
  have H₁ := H y (mem_of_mem_nhds ht) hy'
  have H₂ := H z hz' hz''
  have H₃ := ramp_strict (by norm_num) hy' hz'' (by linarith [hlt.1])
  have Hd : deriv loss x ≠ 0 := by intro hd; rw [hd] at H₁; norm_num at H₁
  exact H₃.ne (mul_right_cancel₀ Hd (by linarith : ramp 0.15 0.4 (y-a) * deriv loss x =
    ramp 0.15 0.4 (z-a) * deriv loss x))

end Climb
