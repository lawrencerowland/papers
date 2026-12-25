import MountainPasses.Ridge.Saddle.RadialGlue

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

variable {d s c : ℝ} {z : ℂ}

def ratio (f : ℝ → ℝ) (c : ℝ) (z : ℂ) :=
  patch f c (direction z) (‖z‖^2) / ‖z‖^2

def move (f : ℝ → ℝ) (c : ℝ) (z : ℂ) : ℂ := √(ratio f c z) • z

@[simp] theorem move_zero (f : ℝ → ℝ) (c : ℝ) : move f c 0 = 0 := by simp [move]

theorem move_hi (hz : 2 ≤ ‖z‖^2) : move f c z = z := by
  rw [move,ratio,patch_hi hz,div_self (by linarith : ‖z‖^2 ≠ 0),Real.sqrt_one,one_smul]

theorem move_far (hz : 2 ≤ ‖z‖) : move f c z = z := move_hi (by nlinarith)

theorem ratio_mul (f : ℝ → ℝ) (c : ℝ) (z : ℂ) :
    ratio f c z * quad z = terrain f c z := by
  by_cases hz : z = 0
  · simp [hz,terrain,quad,S]
  rw [terrain_eq,ratio,← quad_dir z,← mul_assoc,div_mul_cancel₀ _
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]

variable (H : Fits f c)
include H

theorem ratio_cont (hz : z ≠ 0) : ContinuousAt (ratio f c) z := by
  have hs := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hn : ContinuousAt (fun z : ℂ => ‖z‖^2) z := continuousAt_id.norm.pow 2
  exact ((patch_cont H (direction z) hs).comp (f := fun x : ℂ => (direction x,‖x‖^2))
    ((direction_sm hz).continuousAt.prodMk_nhds hn)).div hn hs.ne'

theorem ratio_pos (hz : z ≠ 0) : 0 < ratio f c z :=
  let hs := sq_pos_of_pos (norm_pos_iff.mpr hz)
  div_pos (patch_pos H _ hs) hs

theorem move_sq (hz : z ≠ 0) :
    ‖move f c z‖^2 = patch f c (direction z) (‖z‖^2) := by
  rw [move,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt (ratio_pos H hz).le,
    ratio,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]

theorem move_ne (hz : z ≠ 0) : move f c z ≠ 0 :=
  smul_ne_zero (sqrt_pos.mpr (ratio_pos H hz)).ne' hz

theorem move_dir (hz : z ≠ 0) : direction (move f c z) = direction z :=
  direction_smul (sqrt_pos.mpr (ratio_pos H hz)).ne' _

theorem move_quad (z : ℂ) : quad (move f c z) = terrain f c z := by
  by_cases hz : z = 0
  · simp [hz,terrain,quad,S]
  rw [← quad_dir (move f c z),move_sq H hz,move_dir H hz,terrain_eq]

theorem move_cont : Continuous (move f c) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    obtain ⟨C,hC,h⟩ := W_bound H.scale
    have hp := H.pos
    have h1 := H.scale.pos one_pos
    have ht : Tendsto (fun z : ℂ => √(c*(C*(‖z‖*f 1)))) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun z : ℂ => √(c*(C*(‖z‖*f 1)))) by fun_prop).continuousAt
        (x := 0) |>.tendsto
    rw [ContinuousAt,move_zero]
    apply squeeze_zero_norm' _ ht
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
    by_cases he : z = 0
    · simp [he]
    have hl : ‖z‖ < 1 := by simpa [mem_ball] using hz
    have hq := norm_pos_iff.mpr he
    rw [← Real.sqrt_sq (norm_nonneg (move f c z)),move_sq H he,
      patch_lo (pow_le_one₀ hq.le hl.le)]
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hp.le
    refine (h _ _ (sq_pos_of_pos hq)).trans ?_
    rw [Real.sqrt_sq hq.le]
    exact mul_le_mul_of_nonneg_left (by linarith [H.scale.chord hq hl.le]) hC.le
  exact (ratio_cont H hz).sqrt.smul continuousAt_id

theorem move_injective : Function.Injective (move f c) := by
  intro x y h
  by_cases hx : x = 0
  · rw [hx,move_zero] at h
    exact hx.trans (by_contra fun he => move_ne H (Ne.symm he) h.symm)
  have hy : y ≠ 0 := by
    intro he
    rw [he,move_zero] at h
    exact move_ne H hx h
  have hd : direction x = direction y := by rw [← move_dir H hx,h,move_dir H hy]
  have hs : ‖x‖^2 = ‖y‖^2 := by
    apply (patch_mono H (direction y)).injOn (sq_pos_of_pos (norm_pos_iff.mpr hx))
      (sq_pos_of_pos (norm_pos_iff.mpr hy))
    rw [← move_sq H hy, ← hd,← move_sq H hx,h]
  have he : ratio f c x = ratio f c y := by rw [ratio,hd,hs,ratio]
  rw [move,move,he] at h
  exact (smul_right_injective ℂ (sqrt_pos.mpr (ratio_pos H hy)).ne') h

theorem move_surjective : Function.Surjective (move f c) := by
  intro z
  by_cases hz : z = 0
  · exact ⟨0,by rw [move_zero,hz]⟩
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  let h := fun t : ℝ => ‖move f c (t • unit z)‖
  have hc : Continuous h := ((move_cont H).comp (continuous_id.smul continuous_const)).norm
  have h0 : h 0 ≤ r := by simpa [h] using hr.le
  have hh : ‖(r+2) • unit z‖ = r+2 := by
    rw [norm_smul,unit_norm hz,mul_one,Real.norm_of_nonneg (by positivity)]
  have h1 : r ≤ h (r+2) := by unfold h;rw [move_far (by linarith : 2 ≤ ‖(r+2) • unit z‖),hh];linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show 0 ≤ r+2 by positivity) hc.continuousOn
    (show r ∈ Icc (h 0) (h (r+2)) from ⟨h0,h1⟩)
  refine ⟨t • unit z,?_⟩
  have ha : 0 ≤ t := ht.1
  unfold h move at he
  rw [smul_smul,norm_smul,unit_norm hz,mul_one,Real.norm_of_nonneg (by positivity)] at he
  rw [move,smul_smul,he,unit,smul_inv_smul₀ hr.ne']

theorem move_closed : IsClosedMap (move f c) := by
  intro s hs
  have he : move f c '' s = (move f c '' (closedBall 0 2 ∩ s)) ∪ ({z | 2 ≤ ‖z‖} ∩ s) := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      rcases le_total ‖y‖ 2 with h|h
      · exact Or.inl ⟨y,⟨by simpa using h,hy⟩,rfl⟩
      right
      rw [move_far h]
      exact ⟨h,hy⟩
    rintro (⟨y,hy,rfl⟩|⟨hz,hs⟩)
    · exact ⟨y,hy.2,rfl⟩
    exact ⟨z,hs,move_far hz⟩
  rw [he]
  exact ((((isCompact_closedBall _ _).inter_right hs).image (move_cont H)).isClosed).union
    ((isClosed_le continuous_const continuous_norm).inter hs)

def rays (H : Fits f c) : ℂ ≃ₜ ℂ :=
  (Equiv.ofBijective (move f c) ⟨move_injective H,move_surjective H⟩).toHomeomorphOfContinuousClosed
    (move_cont H) (move_closed H)

end MountainPasses.Ridge.Sector
