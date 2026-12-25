import MountainPasses.Ridge.Saddle.EdgeJet

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

variable {z : ℂ} {d : ℝ}

def angle (z : ℂ) : ℝ := turn |direction z|
def angular (z : ℂ) : ℝ := angle z * smoothTransition (8*angle z-1)
def side (z : ℂ) := 18/π/8 * arcsin (direction z)
def unit (z : ℂ) := ‖z‖⁻¹ • z
def core := sphere (0:ℂ) 1 ∩ {x | turn |quad x| ≤ 1}
def flank := sphere (0:ℂ) 1 ∩ {x | 1 ≤ turn |quad x|}

theorem core_compact : IsCompact core :=
  (isCompact_sphere _ _).inter_right (isClosed_le
    (turn_cont.comp quad_sm.continuous.abs) continuous_const)

theorem flank_compact : IsCompact flank :=
  (isCompact_sphere _ _).inter_right (isClosed_le continuous_const
    (turn_cont.comp quad_sm.continuous.abs))

theorem unit_norm (hz : z ≠ 0) : ‖unit z‖ = 1 := by
  rw [unit,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem unit_dir (hz : z ≠ 0) : direction (unit z) = direction z :=
  direction_smul (inv_ne_zero (norm_ne_zero_iff.mpr hz)) _

theorem unit_quad (hz : z ≠ 0) : quad (unit z) = direction z := by
  have h := unit_dir hz
  rwa [direction,unit_norm hz,one_pow,div_one] at h

theorem mem_core (hz : z ≠ 0) (ht : angle z ≤ 1) : unit z ∈ core :=
  ⟨by rw [mem_sphere,dist_zero_right,unit_norm hz],by
    change turn |quad (unit z)| ≤ 1
    rw [unit_quad hz]
    exact ht⟩

theorem mem_flank (hz : z ≠ 0) (ht : 1 ≤ angle z) : unit z ∈ flank :=
  ⟨by rw [mem_sphere,dist_zero_right,unit_norm hz],by
    change 1 ≤ turn |quad (unit z)|
    rw [unit_quad hz]
    exact ht⟩

theorem angle_cont (hz : z ≠ 0) : ContinuousAt angle z :=
  turn_cont.continuousAt.comp (direction_sm hz).continuousAt.abs

theorem angular_range (z : ℂ) : angular z ∈ Icc (0:ℝ) (angle z) :=
  ⟨mul_nonneg (turn_range _).1 (smoothTransition.nonneg _),
    mul_le_of_le_one_right (turn_range _).1 (smoothTransition.le_one _)⟩

theorem angular_sm (z : ℂ) (hz : z ∈ core) : ContDiffAt ℝ ∞ angular z := by
  have hm : ‖z‖ = 1 := by simpa [mem_sphere] using hz.1
  have hn := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 by rw [hm]; norm_num)
  have ht : angle z ≤ 1 := by
    rw [angle,direction,hm,one_pow,div_one]; exact hz.2
  by_cases he : |direction z| = 1
  · have hl : angle z < 1/8 := by rw [angle,he,turn_one]; norm_num
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(angle_cont hn).preimage_mem_nhds (gt_mem_nhds hl)] with y hy
    rw [angular,smoothTransition.zero_of_nonpos (by linarith [show angle y < 1/8 from hy]),mul_zero]
  have hp := turn_pos.mp (show turn |direction z| < 9 by change angle z < 9; linarith)
  have h1 := Real.contDiffAt_arccos (n := ∞) (by linarith : |direction z| ≠ -1) he
  have ha : ContDiffAt ℝ ∞ angle z :=
    ((h1.comp (f := fun x => |direction x|) z (by simpa only [Real.norm_eq_abs] using (direction_sm hn).norm ℝ (abs_pos.mp hp))).mul
       contDiffAt_const).div_const _
  exact ha.mul (smoothTransition.contDiff.contDiffAt.comp z
    ((contDiffAt_const.mul ha).sub contDiffAt_const))

theorem side_sm (z : ℂ) (hz : z ∈ flank) : ContDiffAt ℝ ∞ side z := by
  have hm : ‖z‖ = 1 := by simpa [mem_sphere] using hz.1
  have hn := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 by rw [hm]; norm_num)
  have ht : 1 ≤ angle z := by
    rw [angle,direction,hm,one_pow,div_one]; exact hz.2
  have he : |direction z| ≠ 1 := by
    intro h
    rw [angle,h,turn_one] at ht
    norm_num at ht
  have hu : direction z ≠ 1 := fun h => he (by simp [h])
  have hl : direction z ≠ -1 := fun h => he (by simp [h])
  exact contDiffAt_const.mul ((Real.contDiffAt_arcsin hl hu).comp z (direction_sm hn))

theorem flank_range (h : 31/32 < turn |d|) :
    31/32 < turn d ∧ turn d < 18-31/32 := by
  rcases le_total 0 d with hd|hd
  · rw [abs_of_nonneg hd] at h
    have ht : turn d ≤ 9 := le_of_not_gt fun hh => by
      have h2 : 0 < -d := turn_pos.mp (by rw [turn_neg];linarith)
      linarith
    exact ⟨h,by linarith⟩
  rw [abs_of_nonpos hd,turn_neg] at h
  have ht : 9 ≤ turn d := le_of_not_gt fun hh => (not_lt_of_ge hd) (turn_pos.mp hh)
  constructor <;> linarith

theorem S_flank (g : FiniteScale f) (hz : z ≠ 0) (ht : 31/32 < angle z) :
    S f z = f ‖z‖ * side z := by
  have hs := sq_pos_of_pos (norm_pos_iff.mpr hz)
  obtain ⟨ha,hb⟩ := flank_range ht
  rw [S,if_neg hz,level_flank g hs ha.le hb.le,Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem S_angle (g : FiniteScale f) (hz : z ≠ 0) (ht : angle z < 9) :
    0 < |S f z| ∧ Q f |S f z| (angular z) = ‖z‖^2 := by
  have hs := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hd : 0 < |direction z| := turn_pos.mp ht
  have ha : |S f z| = Y f (angle z) (‖z‖^2) := by
    rw [S,if_neg hz,angle,← level_pos_side hd]
    rcases lt_or_gt_of_ne (abs_pos.mp hd) with h|h
    · rw [abs_of_neg h,← abs_of_pos (level_pos g (neg_pos.mpr h) hs),
        level_neg,abs_neg]
    rw [abs_of_pos h,abs_of_pos (level_pos g h hs)]
  rw [ha]
  refine ⟨Y_pos g ht hs,?_⟩
  have he := Q_Y g ht hs
  by_cases h : angle z ≤ 1/4
  · rw [at_axis ((angular_range z).2.trans h),← at_axis h]
    exact he
  rw [angular,smoothTransition.one_of_one_le (by linarith),mul_one]
  exact he

end MountainPasses.Ridge.Sector
