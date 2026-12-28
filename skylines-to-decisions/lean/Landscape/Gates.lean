import Landscape.Reflection
import Certificate.Entry

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map Route Route.Gate
open Detours.Descent (Account)
namespace Landscape

variable {N : Ruler} {d b r e : ℝ} {f g : Plane → ℝ}

/-- The opening in East is at x = 1.5, that in West at x = -1.5. -/
def east := base 0
def west := turn east

theorem zero_mem : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩

theorem east_ok : Admissible east := base_admissible zero_mem
theorem west_ok : Admissible west := turn_ok east_ok

theorem east_fits (N : Ruler) : fitsR N east 5 400 := from_coord N (aisle zero_mem)
theorem west_fits (N : Ruler) : fitsR N west 5 400 := fits_turn east_ok (east_fits N)

theorem mid_bound (x : ℝ) : east (x,0) ≤ 400 := by
  rw [east,row_mid]
  have h := sill_range zero_mem x
  exact (mul_le_of_le_one_left (by linarith [h.1] : 0 ≤ sill 0 x) (edge_le x)).trans h.2

theorem east_pass : bestPass east = 400 := pass zero_mem
theorem west_pass : bestPass west = 400 := by
  apply Climb.pass_eq west_ok _ (to_coord (west_fits euclidean))
  intro x
  change east (-x,-(0:ℝ)) ≤ _
  rw [neg_zero]
  exact mid_bound _

theorem distant {x : ℝ} (h : x ≤ 0) : east (x,0) ≤ 388 := by
  rw [east,row_mid,sill_flat _ (by linarith [neg_le_abs (x-1.5)] : 0.05 ≤ |x-1.5|),sub_zero]
  exact mul_le_of_le_one_left (by norm_num) (edge_le _)

theorem visit (T : Journey N P Q d) : ∃ s ∈ Icc (0:ℝ) d, (T.go s).2 = 0 := by
  have hz : 0 ∈ Icc (T.go 0).2 (T.go d).2 := by
    rw [T.start,T.stop]; norm_num [P,Q]
  exact intermediate_value_Icc T.nonneg (continuous_journey T).snd.continuousOn hz

theorem cost_at (hf : Admissible f) {T : Journey N P Q d}
    (ht : Account (f ∘ T.go) 0 d b) {s : ℝ} (hs : s ∈ Icc (0:ℝ) d) :
    800 - f (T.go s) ≤ b := by
  obtain ⟨w,hw,h⟩ := ht
  have j := (h 0 s le_rfl hs.1 hs.2).2
  rw [Function.comp_apply,Function.comp_apply,T.start,show f P = 800 from hf.left] at j
  linarith [(h s d hs.1 hs.2 le_rfl).1]

theorem first_budget {N : Ruler} (h : fitsR N east d b) : 400 ≤ b := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨s,hs,eq⟩ := visit T
  have k := cost_at east_ok ht hs
  rw [show T.go s = ((T.go s).1,0) from Prod.ext rfl eq] at k
  linarith [mid_bound (T.go s).1]

theorem both_cost {T : Journey N P Q d}
    (h : Account (east ∘ T.go) 0 d b) (j : Account (west ∘ T.go) 0 d b) :
    412 ≤ b := by
  obtain ⟨s,hs,eq⟩ := visit T
  have low := cost_at east_ok h hs
  have high := cost_at west_ok j hs
  have z : T.go s = ((T.go s).1,0) := Prod.ext rfl eq
  rw [z] at low high
  change 800 - east (-(T.go s).1,-(0:ℝ)) ≤ b at high
  rw [neg_zero] at high
  rcases le_total (T.go s).1 0 with hr|hr
  · linarith [distant hr]
  · linarith [distant (neg_nonpos.mpr hr)]

/-- Values reached in a vertical map column. The orthographic skyline is their supremum. -/
def columnValues (f : Plane → ℝ) (x : ℝ) := (fun y => f (x,y)) '' strip

theorem column_roof {x : ℝ} (hx : x ∈ strip) :
    IsGreatest (columnValues east x) (max (east (x,-1)) (east (x,1))) := by
  constructor
  · rcases le_total (east (x,-1)) (east (x,1)) with h|h
    · rw [max_eq_right h]; exact ⟨1,by norm_num [strip],rfl⟩
    · rw [max_eq_left h]; exact ⟨-1,by norm_num [strip],rfl⟩
  rintro _ ⟨y,hy,rfl⟩
  have he : 0 ≤ edge x := by
    by_cases hz : x = -2 ∨ x = 2
    · exact (edge_zero hz).ge
    exact (edge_pos ⟨lt_of_le_of_ne hx.1 (Ne.symm (not_or.mp hz).1),
      lt_of_le_of_ne hx.2 (not_or.mp hz).2⟩).le
  simp only [east,base]
  rcases le_total y (-1) with h|h
  · exact le_max_of_le_left (mul_le_mul_of_nonneg_left
      ((outer_up 0 hx).monotoneOn ⟨hy.1,h⟩ (by norm_num) h) he)
  rcases le_total y 0 with k|k
  · exact le_max_of_le_left (mul_le_mul_of_nonneg_left
      ((south_down zero_mem hx).antitoneOn (by norm_num) ⟨h,k⟩ h) he)
  rcases le_total y 1 with m|m
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      ((north_up zero_mem hx).monotoneOn ⟨k,m⟩ (by norm_num) m) he)
  exact le_max_of_le_right (mul_le_mul_of_nonneg_left
    ((outer_down 0 hx).antitoneOn (by norm_num) ⟨m,hy.2⟩ m) he)

theorem top_equal (x : ℝ) : east (-x,1) = east (x,-1) := by
  simp only [east,base,(rows 0 (-x)).2.2.2.1,(rows 0 x).2.1]
  unfold edge top
  rw [neg_neg]
  ring

theorem sky_equal {x : ℝ} (hx : x ∈ strip) :
    sSup (columnValues east x) = sSup (columnValues west x) := by
  have eq : columnValues west x = columnValues east (-x) := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨-y,strip_neg hy,rfl⟩
    rintro ⟨y,hy,rfl⟩
    refine ⟨-y,strip_neg hy,?_⟩
    change east (-x,- -y) = _
    rw [neg_neg]
  rw [eq,(column_roof hx).csSup_eq,(column_roof (strip_neg hx)).csSup_eq,
    top_equal,← top_equal (-x),neg_neg,max_comm]

end Landscape
