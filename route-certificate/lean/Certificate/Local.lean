import Certificate.Blend

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate.Sample

variable {ε δ x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


local notation "S" => Real.smoothTransition

theorem rim (h₀ : Small a δ ε) {p : Plane} (hp : p ∈ frame) (he : p ∉ Sard.inner) :
    hill a δ ε p = 0 := by
  obtain ⟨x,y⟩ := p
  rw [← square_eq] at hp
  change (x ∈ strip ∧ y ∈ strip) at hp
  by_cases hq : x = -2 ∨ x = 2
  · simp only [hill,edge_zero hq,zero_mul]
  have hx : x ∈ Ioo (-2:ℝ) 2 := ⟨lt_of_le_of_ne hp.1.1 (Ne.symm (not_or.mp hq).1),
    lt_of_le_of_ne hp.1.2 (not_or.mp hq).2⟩
  rcases hp.2.1.eq_or_lt with h|h
  · simp only [hill,← h,below h₀ _ (by norm_num : (-2:ℝ) ≤ 0),(rows 0 x).1,mul_zero]
  rcases hp.2.2.eq_or_lt with k|k
  · simp only [hill,k,above h₀ _ (by linarith [h₀.cap] : 2*a ≤ 2),(rows 0 x).2.2.2.2,mul_zero]
  exact (he ⟨hx,h,k⟩).elim

theorem pos (he : Small a δ ε) {p : Plane} (hp : p ∈ Sard.inner) : 0 < hill a δ ε p :=
  mul_pos (edge_pos hp.1) (column_range he (Ioo_subset_Icc_self hp.1) hp.2).1

theorem ceiling (hε : Small a δ ε) {p : Plane} (hp : p ∈ frame) : hill a δ ε p ≤ 800 := by
  by_cases he : p ∈ Sard.inner
  · have h := column_range hε (Ioo_subset_Icc_self he.1) he.2
    exact (mul_le_of_le_one_left h.1.le (edge_le _)).trans h.2
  rw [rim hε hp he]
  norm_num

theorem interior (hε : Small a δ ε) (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (hill a δ ε) frame (x,y)) :
    (x,y) ∈ Sard.inner := by
  by_contra hn
  have hmove {s t : ℝ} (hs : s ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*s ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht.2.le),ht.1]
  have h : (x,y) ∈ strip ×ˢ strip := square_eq.symm ▸ hz
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove h.1 hu,hmove h.2 hu⟩)
  rw [rim hε hz hn] at hb
  exact (pos hε ⟨hmove h.1 ht,hmove h.2 ht⟩).not_ge hb

theorem local_bound (hz : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (hill a δ ε) frame (x,y)) :
    ∀ᶠ p in 𝓝 (x,y), hill a δ ε p ≤ hill a δ ε (x,y) := by
  have h : ∀ᶠ p in 𝓝[frame] (x,y), hill a δ ε p ≤ hill a δ ε (x,y) := hm
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (inner_open.mem_nhds hz) inner_sub)] at h
  exact h

theorem max_column (hz : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (hill a δ ε) frame (x,y)) :
    IsLocalMax (altered a δ ε x) y := by
  have hc : Tendsto (fun t : ℝ => (x,t)) (𝓝 y) (𝓝 (x,y)) :=
    (show Continuous (fun t : ℝ => (x,t)) by fun_prop).continuousAt
  exact (hc.eventually (local_bound hz hm)).mono
    (fun _ ht => le_of_mul_le_mul_left ht (edge_pos hz.1))



theorem original_near (h : Small a δ ε) (x : ℝ) (hy : y < 0 ∨ 2*a < y) :
    hill a δ ε =ᶠ[𝓝 (x,y)] base 0 := by
  rcases hy with hy|hy
  · have he : ∀ᶠ p : Plane in 𝓝 (x,y), p.2 < 0 :=
      continuous_snd.continuousAt.eventually (gt_mem_nhds hy)
    exact he.mono (fun p hp => by rw [hill,below h _ hp.le];rfl)
  have he : ∀ᶠ p : Plane in 𝓝 (x,y), 2*a < p.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds hy)
  exact he.mono (fun p hp => by rw [hill,above h _ hp.le];rfl)

/-- If the shift is exactly zero in one column, the height increases
strictly in a transverse direction. This prevents a spurious summit. -/
theorem transverse (h : Small a δ ε) (hx : sign x = 0)
    (hy : y ∈ Icc (0:ℝ) δ) (hm : IsLocalMaxOn (hill a δ ε) frame (x,y)) : False := by
  have hv : sill 0 x = 394 := by unfold sign at hx;linarith
  have hne : x ≠ 1.5 := by
    intro e
    rw [e,sill_centre] at hv
    norm_num at hv
  have hs : |x-1.5| < 0.05 := lt_of_not_ge (fun h' => by
    rw [sill_flat 0 h'] at hv;norm_num at hv)
  have h1 := abs_lt.mp hs
  have hh : x ∈ strip := ⟨by linarith [h1.1],by linarith [h1.2]⟩
  have hy' : y ∈ strip := ⟨by linarith [hy.1],by linarith [hy.2,h.inside,h.cap]⟩
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x+t*1.5,y))
    (by fun_prop) (by simp) (fun _ hu => on_frame (blend_mem hh (by norm_num [strip]) hu) hy')
  let p := (1-t)*x+t*1.5
  have heq : p-1.5 = (1-t)*(x-1.5) := by unfold p;ring
  have hp : |p-1.5| < |x-1.5| := by
    rw [heq,abs_mul,abs_of_pos (sub_pos.mpr ht.2)]
    exact mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr hne)) (by linarith [ht.1])
  have hh' := abs_lt.mp (hp.trans hs)
  have smaller : (p-1.5)^2 < (x-1.5)^2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ hp (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  have hx' : (x-1.5)^2 ≤ 0.0025 := by nlinarith [h1.1,h1.2]
  have hbump := ramp_strict (by norm_num : (0:ℝ) < 0.0025)
    ⟨sq_nonneg _,smaller.le.trans hx'⟩ ⟨sq_nonneg _,hx'⟩ smaller
  have higher : sill 0 x < sill 0 p := by
    unfold sill Climb.Ring.bump
    linarith
  have hs' : 0 < sign p := by unfold sign;linarith
  change hill a δ ε (p,y) ≤ hill a δ ε (x,y) at hb
  simp only [hill,thin_row h _ hy,hx,mul_zero,zero_mul,add_zero,
    edge_one (abs_le.mpr ⟨by linarith [hh'.1],by linarith [hh'.2]⟩ : |p| ≤ 1.6),
    edge_one (abs_le.mpr ⟨by linarith [h1.1],by linarith [h1.2]⟩ : |x| ≤ 1.6),one_mul] at hb
  exact hb.not_gt (higher.trans_le (le_add_of_nonneg_right
    (mul_nonneg (mul_pos h.lower hs').le (ramp_nn ..))))

theorem peaks (h : Small a δ ε) (hz : (x,y) ∈ frame)
    (hm : IsLocalMaxOn (hill a δ ε) frame (x,y)) :
    (x,y) = ((-1:ℝ),(-1:ℝ)) ∨ (x,y) = ((1:ℝ),(1:ℝ)) := by
  by_cases hy : y < 0 ∨ 2*a < y
  · exact Gate.peaks (by norm_num : (0:ℝ) ∈ Icc 0 1) hz
      (hm.congr ((original_near h x hy).filter_mono nhdsWithin_le_nhds) hz)
  push Not at hy
  have hi := interior h hz hm
  have ht := max_column hi hm
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  exfalso
  rcases hy.1.eq_or_lt with hh|hh
  · have ha : StrictAntiOn (altered a δ ε x) (Icc (-1) 0) := by
      intro s hs t hp hk
      rw [below h x hs.2,below h x hp.2]
      exact south_down (by norm_num : (0:ℝ) ∈ Icc 0 1) hx hs hp hk
    exact no_down ht ha (by linarith) hh.ge
  rcases lt_or_ge y δ with hd|hd
  · rcases lt_trichotomy (sign x) 0 with he|he|he
    · exact no_down ht (down_start h he) hh hd.le
    · exact transverse h he ⟨hh.le,hd.le⟩ hm
    exact no_up ht (up_start h he) hh.le hd
  exact no_up ht (blended h hx) hd (by linarith [hy.2,h.cap])

theorem west (h : Small a δ ε) : hill a δ ε (-1,-1) = 800 :=
  (original_near h (-1) (Or.inl (by norm_num : (-1:ℝ) < 0))).eq_of_nhds.trans (Gate.left 0)
theorem east (h : Small a δ ε) : hill a δ ε (1,1) = 800 :=
  (original_near h 1 (Or.inr (by linarith [h.cap] : 2*a < 1))).eq_of_nhds.trans (Gate.right 0)

theorem admissible (h : Small a δ ε) : Admissible (hill a δ ε) := by
  refine ⟨smooth_hill ..,fun _ => rim h,fun _ => pos h,west h,east h,?_⟩
  rintro ⟨x,y⟩ hp
  refine ⟨peaks h hp,fun hm => ?_⟩
  have hh : hill a δ ε (x,y) = 800 := by
    rcases hm with hm|hm
    · rw [hm,west h]
    rw [hm,east h]
  apply IsMaxOn.localize
  intro p hp'
  exact (ceiling h hp').trans_eq hh.symm

end Route.Gate.Sample
