import Landscape.Bridge

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map Route
open Detours.Descent (Account)
namespace Landscape.Many


/- Generalise the columns of Certificate.Sill and Certificate.Summits.
   The old model fixed one bump in the middle row. Here any smooth
   profile with the given range can occupy that row. -/
structure Valley where
  height : ℝ → ℝ
  smooth : ContDiff ℝ ∞ height
  bounds : ∀ x, height x ∈ Icc (388:ℝ) 400

variable {V : Valley} {x y u t : ℝ}

local notation "S" => Real.smoothTransition

def column (V : Valley) (x y : ℝ) :=
  V.height x + (top (-1) x - V.height x)*S (-y) + (top 1 x - V.height x)*S y
  - top (-1) x*S (-y-1) - top 1 x*S (y-1)

def base (V : Valley) (p : Plane) := edge p.1 * column V p.1 p.2

theorem smooth (V : Valley) : ContDiff ℝ ∞ (base V) := by
  have ht : ContDiff ℝ ∞ S := smoothTransition.contDiff
  have hv := V.smooth
  unfold base column
  fun_prop

theorem outer_south (V : Valley) (x : ℝ) (hy : y ≤ -1) :
    column V x y = top (-1) x*(1-S (-y-1)) := by
  unfold column
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ -y),
    smoothTransition.zero_of_nonpos (by linarith : y ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : y-1 ≤ 0)]
  ring

theorem south (V : Valley) (x : ℝ) (hy : y ∈ Icc (-1:ℝ) 0) :
    column V x y = V.height x + (top (-1) x - V.height x)*S (-y) := by
  unfold column
  rw [smoothTransition.zero_of_nonpos hy.2,
    smoothTransition.zero_of_nonpos (by linarith [hy.1] : -y-1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith [hy.2] : y-1 ≤ 0)]
  ring

theorem north (V : Valley) (x : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    column V x y = V.height x + (top 1 x - V.height x)*S y := by
  unfold column
  rw [smoothTransition.zero_of_nonpos (neg_nonpos.mpr hy.1),
    smoothTransition.zero_of_nonpos (by linarith [hy.1] : -y-1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith [hy.2] : y-1 ≤ 0)]
  ring

theorem outer_north (V : Valley) (x : ℝ) (hy : 1 ≤ y) :
    column V x y = top 1 x*(1-S (y-1)) := by
  unfold column
  rw [smoothTransition.one_of_one_le hy,
    smoothTransition.zero_of_nonpos (by linarith : -y ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : -y-1 ≤ 0)]
  ring

theorem rows (V : Valley) (x : ℝ) :
    column V x (-2) = 0 ∧ column V x (-1) = top (-1) x ∧
    column V x 0 = V.height x ∧ column V x 1 = top 1 x ∧ column V x 2 = 0 := by
  rw [outer_south _ _ (by norm_num : (-2:ℝ) ≤ -1), outer_south _ _ le_rfl,
    north _ _ (by norm_num : (0:ℝ) ∈ Icc 0 1),outer_north _ _ le_rfl,
    outer_north _ _ (by norm_num : (1:ℝ) ≤ 2)]
  norm_num [smoothTransition.one_of_one_le,smoothTransition.zero_of_nonpos]

theorem row_mid (V : Valley) (x : ℝ) : base V (x,0) = edge x * V.height x := by
  simp only [base,(rows V x).2.2.1]

theorem south_down (V : Valley) (hx : x ∈ strip) :
    StrictAntiOn (column V x) (Icc (-1:ℝ) 0) := by
  intro s hs t ht hst
  rw [south V x ht,south V x hs]
  apply add_lt_add_left
  have hp : 0 < top (-1) x - V.height x := by linarith [(high hx okN).1,(V.bounds x).2]
  apply mul_lt_mul_of_pos_left _ hp
  exact step_strict ⟨by linarith [ht.2],by linarith [ht.1]⟩
    ⟨by linarith [hs.2],by linarith [hs.1]⟩ (by linarith)

theorem north_up (V : Valley) (hx : x ∈ strip) :
    StrictMonoOn (column V x) (Icc (0:ℝ) 1) := by
  intro s hs t ht hst
  rw [north V x hs,north V x ht]
  apply add_lt_add_left
  exact mul_lt_mul_of_pos_left (step_strict hs ht hst)
    (by linarith [(high hx okP).1,(V.bounds x).2])

theorem outer_up (V : Valley) (hx : x ∈ strip) :
    StrictMonoOn (column V x) (Icc (-2:ℝ) (-1)) := by
  intro s hs t ht hst
  rw [outer_south V x hs.2,outer_south V x ht.2]
  apply mul_lt_mul_of_pos_left _ (by linarith [(high hx okN).1])
  apply sub_lt_sub_left
  exact step_strict ⟨by linarith [ht.2],by linarith [ht.1]⟩
    ⟨by linarith [hs.2],by linarith [hs.1]⟩ (by linarith)

theorem outer_down (V : Valley) (hx : x ∈ strip) :
    StrictAntiOn (column V x) (Icc (1:ℝ) 2) := by
  intro s hs t ht hst
  rw [outer_north V x ht.1,outer_north V x hs.1]
  apply mul_lt_mul_of_pos_left _ (by linarith [(high hx okP).1])
  apply sub_lt_sub_left
  exact step_strict ⟨by linarith [hs.1],by linarith [hs.2]⟩
    ⟨by linarith [ht.1],by linarith [ht.2]⟩ (by linarith)

/-- The four monotone pieces of a column meet only at the central low
point and the two summit rows. -/
theorem inside_column (V : Valley) (hx : x ∈ strip)
    (hy : y ∈ Ioo (-2:ℝ) 2) : 0 < column V x y ∧ column V x y ≤ 800 := by
  obtain ⟨a,b,c,d,g⟩ := rows V x
  have hn := (high hx okN).2
  have hp := (high hx okP).2
  have hm := (V.bounds x).1
  rcases le_total y (-1) with h|h
  · have hh : y ∈ Icc (-2:ℝ) (-1) := ⟨hy.1.le,h⟩
    exact ⟨a ▸ outer_up V hx (by norm_num) hh hy.1,
      ((outer_up V hx).monotoneOn hh (by norm_num) h).trans (b.le.trans hn)⟩
  rcases le_total y 0 with h'|h'
  · have hh : y ∈ Icc (-1:ℝ) 0 := ⟨h,h'⟩
    have hs := (south_down V hx).antitoneOn
    exact ⟨by linarith [hs hh (by norm_num) h'],(hs (by norm_num) hh h).trans (b.le.trans hn)⟩
  rcases le_total y 1 with k|k
  · have hh : y ∈ Icc (0:ℝ) 1 := ⟨h',k⟩
    have hs := (north_up V hx).monotoneOn
    exact ⟨by linarith [hs (by norm_num) hh h'],(hs hh (by norm_num) k).trans (d.le.trans hp)⟩
  have hh : y ∈ Icc (1:ℝ) 2 := ⟨k,hy.2.le⟩
  exact ⟨g ▸ outer_down V hx hh (by norm_num) hy.2,
    ((outer_down V hx).antitoneOn (by norm_num) hh k).trans (d.le.trans hp)⟩

/- The rim and row arguments adapt Climb.Peak, using its taper and
the shared summit profiles. The middle column is different. -/
theorem rim (V : Valley) {p : Plane} (hp : p ∈ frame) (he : p ∉ Sard.inner) :
    base V p = 0 := by
  obtain ⟨x,y⟩ := p
  rw [← square_eq] at hp
  change (x ∈ strip ∧ y ∈ strip) at hp
  by_cases h : x = -2 ∨ x = 2
  · simp only [base,edge_zero h,zero_mul]
  have hx : x ∈ Ioo (-2:ℝ) 2 := ⟨lt_of_le_of_ne hp.1.1 (Ne.symm (not_or.mp h).1),
    lt_of_le_of_ne hp.1.2 (not_or.mp h).2⟩
  rcases hp.2.1.eq_or_lt with h|h
  · simp only [base,← h,(rows V x).1,mul_zero]
  rcases hp.2.2.eq_or_lt with k|k
  · simp only [base,k,(rows V x).2.2.2.2,mul_zero]
  exact (he ⟨hx,h,k⟩).elim

theorem pos (V : Valley) {p : Plane} (hp : p ∈ Sard.inner) : 0 < base V p :=
  mul_pos (edge_pos hp.1) (inside_column V (Ioo_subset_Icc_self hp.1) hp.2).1

theorem ceiling (V : Valley) {p : Plane} (hp : p ∈ frame) : base V p ≤ 800 := by
  by_cases he : p ∈ Sard.inner
  · have h := inside_column V (Ioo_subset_Icc_self he.1) he.2
    exact (mul_le_of_le_one_left h.1.le (edge_le _)).trans h.2
  rw [rim V hp he]
  norm_num

theorem interior (V : Valley) (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (base V) frame (x,y)) :
    (x,y) ∈ Sard.inner := by
  by_contra hn
  have hmove {s t : ℝ} (hs : s ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*s ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht.2.le),ht.1]
  have h : (x,y) ∈ strip ×ˢ strip := square_eq.symm ▸ hz
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove h.1 hu,hmove h.2 hu⟩)
  rw [rim V hz hn] at hb
  exact (pos V ⟨hmove h.1 ht,hmove h.2 ht⟩).not_ge hb

theorem local_bound (hz : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (base V) frame (x,y)) :
    ∀ᶠ p in 𝓝 (x,y), base V p ≤ base V (x,y) := by
  have h : ∀ᶠ p in 𝓝[frame] (x,y), base V p ≤ base V (x,y) := hm
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (inner_open.mem_nhds hz) inner_sub)] at h
  exact h

theorem max_column (hz : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (base V) frame (x,y)) :
    IsLocalMax (column V x) y := by
  have hc : Tendsto (fun t : ℝ => (x,t)) (𝓝 y) (𝓝 (x,y)) :=
    (show Continuous (fun t : ℝ => (x,t)) by fun_prop).continuousAt
  exact (hc.eventually (local_bound hz hm)).mono
    (fun _ ht => le_of_mul_le_mul_left ht (edge_pos hz.1))

theorem summit (hz : (x,y) ∈ Sard.inner) (hm : IsLocalMaxOn (base V) frame (x,y))
    (hu : |u| ≤ 1) (hk : ∀ t, column V t y = top u t) : x = u := by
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


theorem peaks (V : Valley) (hz : (x,y) ∈ frame)
    (hm : IsLocalMaxOn (base V) frame (x,y)) :
    (x,y) = ((-1:ℝ),(-1:ℝ)) ∨ (x,y) = ((1:ℝ),(1:ℝ)) := by
  have hi := interior V hz hm
  have hx : x ∈ strip := Ioo_subset_Icc_self hi.1
  have hc := max_column hi hm
  rcases lt_trichotomy y (-1) with h|h|h
  · exact (no_up hc (outer_up V hx) hi.2.1.le h).elim
  · subst y
    exact Or.inl (Prod.ext (summit hi hm okN (fun t => (rows V t).2.1)) rfl)
  rcases le_total y 0 with h'|h'
  · exact (no_down hc (south_down V hx) h h').elim
  rcases lt_trichotomy y 1 with k|k|k
  · exact (no_up hc (north_up V hx) h' k).elim
  · subst y
    exact Or.inr (Prod.ext (summit hi hm okP (fun t => (rows V t).2.2.2.1)) rfl)
  exact (no_down hc (outer_down V hx) k hi.2.2.le).elim

theorem left (V : Valley) : base V (-1,-1) = 800 := by
  simp only [base,(rows V (-1)).2.1,edge_one (by norm_num : |(-1:ℝ)| ≤ 1.6)]
  norm_num [top]

theorem right (V : Valley) : base V (1,1) = 800 := by
  simp only [base,(rows V 1).2.2.2.1,edge_one (by norm_num : |(1:ℝ)| ≤ 1.6)]
  norm_num [top]

theorem valid (V : Valley) : Admissible (base V) := by
  refine ⟨smooth V,fun _ => rim V,fun _ => pos V,left V,right V,?_⟩
  rintro ⟨x,y⟩ hp
  refine ⟨peaks V hp,fun h => ?_⟩
  have hh : base V (x,y) = 800 := by
    rcases h with h|h
    · rw [h,left]
    rw [h,right]
  apply IsMaxOn.localize
  intro p hp'
  exact (ceiling V hp').trans_eq hh.symm

end Landscape.Many
