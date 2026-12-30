import Missing.Readings
import Missing.Pass

/-! A smooth family with a fixed pass m and adjustable horizontal spread.
Only its construction and the track are used for the single-reading result. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff
namespace Missing
open Paired.Sard Paired.Layout Metric
namespace Single
variable {x y z m t : ℝ} {p : Plane}

def flank (t x : ℝ) := smoothTransition ((1+exp t)*(4-x^2))
def crown (x : ℝ) := 4*x^2 / (1+x^2)^2
def spine (m x : ℝ) := m+(800-m)*crown x
def fall (t x y : ℝ) := exp (exp (-t) * -((y-track x)^2))

def hill (m t : ℝ) (p : Plane) :=
  flank t p.1 * flank t p.2 * spine m p.1 * fall t p.1 p.2

theorem joint (m : ℝ) : ContDiff ℝ ∞ (Function.uncurry (hill m)) := by
  have hf : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have ht : ContDiff ℝ ∞ track := track_smooth
  unfold Function.uncurry hill flank spine crown fall
  fun_prop (disch := intros; positivity)

theorem smooth (m t : ℝ) : ContDiff ℝ ∞ (hill m t) :=
  (joint m).comp (f := fun p : Plane => (t,p)) (contDiff_const.prodMk contDiff_id)

private theorem joint_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Plane → E} (h : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry (fun u => fderiv ℝ (F u))) := by
  let G : ℝ × Plane → Plane → E := fun p => F p.1
  have hc : ContDiff ℝ ∞ (Function.uncurry G) :=
    h.comp (f := fun p : (ℝ × Plane) × Plane => (p.1.1,p.2))
      ((contDiff_fst.fst).prodMk contDiff_snd)
  exact ContDiff.fderiv (f := G) (g := Prod.snd) hc contDiff_snd (by simp)

theorem common_bound (m a b : ℝ) :
    ∃ H : ℝ, 0 < H ∧ ∀ t ∈ Icc a b, bounded (hill m t) H := by
  have h1 := joint_derivative (F := hill m) (joint m)
  have hc := (joint_derivative (F := fun u => fderiv ℝ (hill m u)) h1).continuous
  have hcompact : IsCompact (Icc a b ×ˢ frame) := isCompact_Icc.prod frame_compact
  obtain ⟨H,hH⟩ := hcompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max H 1,by positivity,?_⟩
  intro t ht p hp
  exact (hH (t,p) ⟨ht,inner_sub hp⟩).trans (le_max_left _ _)

theorem flank_le (t x : ℝ) : flank t x ≤ 1 := smoothTransition.le_one _
theorem flank_nonneg (t x : ℝ) : 0 ≤ flank t x := smoothTransition.nonneg _
theorem flank_pos (t : ℝ) (hx : x ∈ Ioo (-2:ℝ) 2) : 0 < flank t x :=
  smoothTransition.pos_of_pos (mul_pos (by positivity) (by nlinarith [hx.1,hx.2]))
theorem flank_zero (t : ℝ) (hx : 2 ≤ |x|) : flank t x = 0 :=
  smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [sq_abs x]))
theorem flank_full (t : ℝ) (hx : |x| ≤ 1) : flank t x = 1 := by
  apply smoothTransition.one_of_one_le
  have ha : 1 ≤ 4-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  exact one_le_mul_of_one_le_of_one_le (by linarith [exp_pos t]) ha

theorem flank_mono (t : ℝ) (h : |y| ≤ |x|) : flank t x ≤ flank t y := by
  apply smoothTransition.monotone
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (by positivity)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem crown_nonneg (x : ℝ) : 0 ≤ crown x := by unfold crown; positivity
theorem crown_le (x : ℝ) : crown x ≤ 1 := by
  rw [crown,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x^2-1)]

theorem crown_rise (h : |x| < |y|) (hy : |y| ≤ 1) : crown x < crown y := by
  have ha : x^2 < y^2 := by nlinarith [abs_nonneg x,sq_abs x,sq_abs y]
  have hb : x^2 < 1 := by nlinarith [abs_nonneg x,sq_abs x]
  have hh : y^2 ≤ 1 := by nlinarith [abs_nonneg y,sq_abs y]
  have hc : x^2*y^2 < 1 := (mul_le_of_le_one_right (sq_nonneg x) hh).trans_lt hb
  rw [crown,crown,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hc)]

theorem crown_drop (h : |y| < |x|) (hy : 1 ≤ |y|) : crown x < crown y := by
  have ha : y^2 < x^2 := by nlinarith [abs_nonneg y,sq_abs y,sq_abs x]
  have hb : 1 ≤ y^2 := by nlinarith [sq_abs y]
  have hc : 1 < x^2*y^2 := (hb.trans_lt ha).trans_le (le_mul_of_one_le_right (sq_nonneg x) hb)
  rw [crown,crown,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hc)]

theorem spine_min (hm : m ∈ Ioo (0:ℝ) 800) (x : ℝ) : m ≤ spine m x :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hm.2.le) (crown_nonneg x))
theorem spine_max (hm : m ∈ Ioo (0:ℝ) 800) (x : ℝ) : spine m x ≤ 800 := by
  unfold spine
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr hm.2.le) (crown_le x)]
theorem spine_strict (hm : m ∈ Ioo (0:ℝ) 800) (hx : x ≠ 0) : m < spine m x :=
  lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hm.2) (by unfold crown; positivity))

theorem fall_le (t x y : ℝ) : fall t x y ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (neg_nonpos.mpr (sq_nonneg _)))
theorem fall_on (t x : ℝ) : fall t x (track x) = 1 := by simp [fall]

theorem on_spine (m t x : ℝ) : hill m t (x,track x) = flank t x * spine m x := by
  simp only [hill,flank_full t (track_abs x),mul_one,fall_on]

end Single
end Missing
