import Grooves.Tilt
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Tilt
open Route
variable (A : Tilt) (B : Pulse) {n i : ℕ} {x y t a b d e : ℝ} {p q u v : Plane} {N : Ruler}

theorem off_neg (x y : ℝ) : offset (-x) (-y) = -offset x y := by
  rw [offset,offset,axis_odd];ring

theorem r2_neg (x y : ℝ) : r2 (-x) (-y) = r2 x y := by simp [r2,off_neg]
theorem probe_neg (p : Plane) : probe (-p) = reflect (probe p) := by simp [probe,reflect,off_neg]
theorem axis_zero : axis 0 = 0 := axis_id (by norm_num)

theorem phi_bound (p : Plane) : |A.fan.opening 0 (direction (probe p))| ≤ 1 := by
  rcases lt_or_eq_of_le (rho_nonneg (probe p)) with h|h
  · exact (A.fan.opening_bounds A.fan.positive (dir_unit h)).1
  rw [rho_zero h.symm]
  simp [direction,Fan.opening,Fan.lat]

theorem cut_bounds (p : Plane) : 0 ≤ A.cut B p ∧ A.cut B p ≤ 2*B.b (r2 p.1 p.2) := by
  have hh := (B.bounds (r2 p.1 p.2)).1
  have hv := abs_le.mp (A.phi_bound p)
  unfold cut
  constructor
  · exact mul_nonneg hh (sub_nonneg.mpr hv.2)
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) hh

theorem cut_off (h : 1/32 ≤ r2 x y) : A.cut B (x,y) = 0 := by
  simp only [cut,B.high _ h,zero_mul]

theorem cut_smooth : ContDiff ℝ ∞ (A.cut B) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases lt_or_eq_of_le (rho_nonneg (probe p)) with h|h
  · have hd := (dir_smoothAt h).comp p probe_smooth.contDiffAt
    have hh := (A.fan.opening_smoothAt A.fan.positive
      (in_unitBox (dir_unit h))).comp p hd
    exact (B.smooth.comp r2_smooth).contDiffAt.mul (contDiffAt_const.sub hh)
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  have hp : r2 p.1 p.2 < 1/200 := by rw [← rho2,← h];norm_num
  filter_upwards [r2_smooth.continuous.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  rw [cut,B.low _ hq.le,zero_mul]

theorem map_smooth : ContDiff ℝ ∞ (A.mapH B) := by
  have hp : ContDiff ℝ ∞ (fun p : Plane => bare p.1 p.2) := by
    unfold bare offset crown
    fun_prop
  exact ((Climb.edge_smooth.comp contDiff_fst).mul (Climb.edge_smooth.comp contDiff_snd)).mul
    (hp.sub (A.cut_smooth B))

theorem rim {p : Plane} (hp : p ∈ frame) (he : p ∉ Sard.inner) : A.mapH B p = 0 := by
  obtain ⟨x,y⟩ := p
  rw [← square_eq] at hp
  change (x ∈ strip ∧ y ∈ strip) at hp
  by_cases h : x = -2 ∨ x = 2
  · simp only [mapH,edge_zero h,zero_mul]
  have hx : x ∈ Ioo (-2:ℝ) 2 := ⟨lt_of_le_of_ne hp.1.1 (Ne.symm (not_or.mp h).1),
    lt_of_le_of_ne hp.1.2 (not_or.mp h).2⟩
  by_cases k : y = -2 ∨ y = 2
  · simp only [mapH,edge_zero k,mul_zero,zero_mul]
  exact (he ⟨hx,lt_of_le_of_ne hp.2.1 (Ne.symm (not_or.mp k).1),
    lt_of_le_of_ne hp.2.2 (not_or.mp k).2⟩).elim

theorem bare_pos (hx : x ∈ strip) (hy : y ∈ strip) : 12 < bare x y := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (axis_bound x)
  have h : (y-axis x)^2 ≤ 16 := by nlinarith [hy.1,hy.2]
  unfold bare offset
  linarith [(crown_range hx).1]

theorem pos (hp : p ∈ Sard.inner) : 0 < A.mapH B p := by
  apply mul_pos (mul_pos (edge_pos hp.1) (edge_pos hp.2))
  have h := bare_pos (Ioo_subset_Icc_self hp.1) (Ioo_subset_Icc_self hp.2)
  linarith [(A.cut_bounds B p).2,(B.bounds (r2 p.1 p.2)).2]

theorem ceiling (hp : p ∈ frame) : A.mapH B p ≤ 800 := by
  rw [← square_eq] at hp
  have hh : bare p.1 p.2-A.cut B p ≤ 800 := by
    unfold bare
    linarith [(A.cut_bounds B p).1,(crown_range hp.1).2,sq_nonneg (offset p.1 p.2)]
  exact (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (Climb.Ring.edge_nn _) (Climb.Ring.edge_nn _))).trans
    (mul_le_of_le_one_left (by norm_num)
      (mul_le_one₀ (edge_le _) (Climb.Ring.edge_nn _) (edge_le _)))

theorem interior (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (A.mapH B) frame (x,y)) :
    (x,y) ∈ Sard.inner := by
  by_contra hn
  have hmove {s t : ℝ} (hs : s ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)*s ∈ Ioo (-2:ℝ) 2 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht.2.le),ht.1]
  have h : (x,y) ∈ strip ×ˢ strip := square_eq.symm ▸ hz
  obtain ⟨t,ht,hb⟩ := nearby hm (fun t => ((1-t)*x,(1-t)*y))
    (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove h.1 hu,hmove h.2 hu⟩)
  rw [A.rim B hz hn] at hb
  exact (A.pos B ⟨hmove h.1 ht,hmove h.2 ht⟩).not_ge hb

end Tilt

end Sharp
end Grooves
