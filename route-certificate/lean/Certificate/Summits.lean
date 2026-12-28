import Certificate.Sill

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
namespace Route.Gate

variable {ε x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}

/-- The four monotone pieces of a column meet only at the central low
point and the two summit rows. -/
theorem inside_column (he : ε ∈ Icc (0:ℝ) 1) (hx : x ∈ strip)
    (hy : y ∈ Ioo (-2:ℝ) 2) : 0 < column ε x y ∧ column ε x y ≤ 800 := by
  obtain ⟨a,b,c,d,g⟩ := rows ε x
  have hn := (high hx okN).2
  have hp := (high hx okP).2
  have hm := (sill_range he x).1
  rcases le_total y (-1) with h|h
  · have hh : y ∈ Icc (-2:ℝ) (-1) := ⟨hy.1.le,h⟩
    exact ⟨a ▸ outer_up ε hx (by norm_num) hh hy.1,
      ((outer_up ε hx).monotoneOn hh (by norm_num) h).trans (b.le.trans hn)⟩
  rcases le_total y 0 with h'|h'
  · have hh : y ∈ Icc (-1:ℝ) 0 := ⟨h,h'⟩
    have hs := (south_down he hx).antitoneOn
    exact ⟨by linarith [hs hh (by norm_num) h'],(hs (by norm_num) hh h).trans (b.le.trans hn)⟩
  rcases le_total y 1 with k|k
  · have hh : y ∈ Icc (0:ℝ) 1 := ⟨h',k⟩
    have hs := (north_up he hx).monotoneOn
    exact ⟨by linarith [hs (by norm_num) hh h'],(hs hh (by norm_num) k).trans (d.le.trans hp)⟩
  have hh : y ∈ Icc (1:ℝ) 2 := ⟨k,hy.2.le⟩
  exact ⟨g ▸ outer_down ε hx hh (by norm_num) hy.2,
    ((outer_down ε hx).antitoneOn (by norm_num) hh k).trans (d.le.trans hp)⟩

/- The rim and row arguments adapt Climb.Peak, using its taper and
the shared summit profiles. The middle column is different. -/
theorem rim (ε : ℝ) {p : Plane} (hp : p ∈ frame) (he : p ∉ Sard.inner) :
    base ε p = 0 := by
  obtain ⟨x,y⟩ := p
  rw [← square_eq] at hp
  change (x ∈ strip ∧ y ∈ strip) at hp
  by_cases h : x = -2 ∨ x = 2
  · simp only [base,edge_zero h,zero_mul]
  have hx : x ∈ Ioo (-2:ℝ) 2 := ⟨lt_of_le_of_ne hp.1.1 (Ne.symm (not_or.mp h).1),
    lt_of_le_of_ne hp.1.2 (not_or.mp h).2⟩
  rcases hp.2.1.eq_or_lt with h|h
  · simp only [base,← h,(rows ε x).1,mul_zero]
  rcases hp.2.2.eq_or_lt with k|k
  · simp only [base,k,(rows ε x).2.2.2.2,mul_zero]
  exact (he ⟨hx,h,k⟩).elim

theorem pos (he : ε ∈ Icc (0:ℝ) 1) {p : Plane} (hp : p ∈ Sard.inner) : 0 < base ε p :=
  mul_pos (edge_pos hp.1) (inside_column he (Ioo_subset_Icc_self hp.1) hp.2).1

theorem ceiling (hε : ε ∈ Icc (0:ℝ) 1) {p : Plane} (hp : p ∈ frame) : base ε p ≤ 800 := by
  by_cases he : p ∈ Sard.inner
  · have h := inside_column hε (Ioo_subset_Icc_self he.1) he.2
    exact (mul_le_of_le_one_left h.1.le (edge_le _)).trans h.2
  rw [rim ε hp he]
  norm_num

theorem interior (hε : ε ∈ Icc (0:ℝ) 1) (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (base ε) frame (x,y)) :
    (x,y) ∈ Sard.inner := by
  by_contra hn
  have hmove {s t : ℝ} (hs : s ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*s ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht.2.le),ht.1]
  have h : (x,y) ∈ strip ×ˢ strip := square_eq.symm ▸ hz
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove h.1 hu,hmove h.2 hu⟩)
  rw [rim ε hz hn] at hb
  exact (pos hε ⟨hmove h.1 ht,hmove h.2 ht⟩).not_ge hb

theorem local_bound (hz : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (base ε) frame (x,y)) :
    ∀ᶠ p in 𝓝 (x,y), base ε p ≤ base ε (x,y) := by
  have h : ∀ᶠ p in 𝓝[frame] (x,y), base ε p ≤ base ε (x,y) := hm
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (inner_open.mem_nhds hz) inner_sub)] at h
  exact h

theorem max_column (hz : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (base ε) frame (x,y)) :
    IsLocalMax (column ε x) y := by
  have hc : Tendsto (fun t : ℝ => (x,t)) (𝓝 y) (𝓝 (x,y)) :=
    (show Continuous (fun t : ℝ => (x,t)) by fun_prop).continuousAt
  exact (hc.eventually (local_bound hz hm)).mono
    (fun _ ht => le_of_mul_le_mul_left ht (edge_pos hz.1))

theorem summit (hz : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (base ε) frame (x,y))
    (hu : |u| ≤ 1) (hk : ∀ t, column ε t y = top u t) : x = u := by
  by_contra hn
  have hx : x ∈ strip := Ioo_subset_Icc_self hz.1
  have hu' : u ∈ strip := ⟨by linarith [(abs_le.mp hu).1],by linarith [(abs_le.mp hu).2]⟩
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x+t*u,y))
    (by fun_prop) (by simp) (fun _ h => on_frame (blend_mem hx hu' h) (Ioo_subset_Icc_self hz.2))
  simp only [base,hk] at hb
  have hq : ((1-t)*x+t*u-u)^2 < (x-u)^2 := by
    rw [show (1-t)*x+t*u-u = (1-t)*(x-u) by ring,mul_pow]
    exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      (by nlinarith [ht.1,ht.2])
  have hh : top u x < top u ((1-t)*x+t*u) := by unfold top; linarith
  exact hb.not_gt ((mul_lt_mul_of_pos_left hh (edge_pos hz.1)).trans_le
    (mul_le_mul_of_nonneg_right (edge_toward x hu ht) (by linarith [(high hx hu).1])))


theorem peaks (he : ε ∈ Icc (0:ℝ) 1) (hz : (x,y) ∈ frame)
    (hm : IsLocalMaxOn (base ε) frame (x,y)) :
    (x,y) = ((-1:ℝ),(-1:ℝ)) ∨ (x,y) = ((1:ℝ),(1:ℝ)) := by
  have hi := interior he hz hm
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  have hc := max_column hi hm
  rcases lt_trichotomy y (-1) with h|h|h
  · exact (no_up hc (outer_up ε hx) hi.2.1.le h).elim
  · subst y
    exact Or.inl (Prod.ext (summit hi hm okN (fun t => (rows ε t).2.1)) rfl)
  rcases le_total y 0 with h'|h'
  · exact (no_down hc (south_down he hx) h h').elim
  rcases lt_trichotomy y 1 with k|k|k
  · exact (no_up hc (north_up he hx) h' k).elim
  · subst y
    exact Or.inr (Prod.ext (summit hi hm okP (fun t => (rows ε t).2.2.2.1)) rfl)
  exact (no_down hc (outer_down ε hx) k hi.2.2.le).elim

theorem left (ε : ℝ) : base ε (-1,-1) = 800 := by
  simp only [base,(rows ε (-1)).2.1,edge_one (by norm_num : |(-1:ℝ)| ≤ 1.6)]
  norm_num [top]

theorem right (ε : ℝ) : base ε (1,1) = 800 := by
  simp only [base,(rows ε 1).2.2.2.1,edge_one (by norm_num : |(1:ℝ)| ≤ 1.6)]
  norm_num [top]

theorem base_admissible (he : ε ∈ Icc (0:ℝ) 1) : Admissible (base ε) := by
  refine ⟨smooth ε,fun _ => rim ε,fun _ => pos he,left _,right _,?_⟩
  rintro ⟨x,y⟩ hp
  refine ⟨peaks he hp,fun h => ?_⟩
  have hh : base ε (x,y) = 800 := by
    rcases h with h|h
    · rw [h,left]
    rw [h,right]
  apply IsMaxOn.localize
  intro p hp'
  exact (ceiling he hp').trans_eq hh.symm

end Route.Gate
