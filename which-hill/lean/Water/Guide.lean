import Water.Mileage

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Thread
open Paired Paired.Sard

open Last

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}


/-! Approach the joining row by moving only a fraction of the way
towards the crest. At the endpoint of the allowed amplitude interval
this fraction has to start growing on arbitrarily small scales. -/

def guide (u : ℝ) (m : ℝ → ℝ) (y : ℝ) := west y + m y * centre u y

variable {m : ℝ → ℝ}

structure Ramp (u : ℝ) (m : ℝ → ℝ) : Prop where
  cont : Continuous m
  zero : ∀ y ≤ 0, m y = 0
  unit : ∀ y, 0 ≤ m y ∧ m y ≤ 1
  full : ∀ y, 1/64 ≤ y → m y = 1
  safe : ∀ y ∈ Ioc (0:ℝ) (1/64), m y < 1 →
    (1-m y)*gain u/8 ≤ 1/16-4*y

theorem centre_bound (u y : ℝ) : |centre u y| ≤ 1 := by
  rw [← row]
  exact east_bdd _ _

theorem guide_cont (h : Ramp u m) : Continuous (guide u m) := by
  have hc : Continuous west := by unfold west;fun_prop
  apply hc.add
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hd,hh⟩ := Metric.continuousAt_iff.mp (h.cont.continuousAt (x := 0)) ε hε
    refine ⟨δ,hd,fun x hx => ?_⟩
    have hi := hh hx
    rw [Real.dist_eq,h.zero 0 le_rfl,sub_zero] at hi
    rw [Real.dist_eq,h.zero 0 le_rfl,zero_mul,sub_zero,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (centre_bound u x)).trans_lt hi
  exact h.cont.continuousAt.mul (centre_limit u ht).continuousAt

theorem guide_left (h : Ramp u m) (hy : y ≤ 0) : guide u m y = west y := by
  rw [guide,h.zero _ hy,zero_mul,add_zero]

theorem guide_right (hy : 0 ≤ y) : guide u m y = m y * centre u y := by
  rw [guide,west,smoothTransition.zero_of_nonpos (show -2*y ≤ 0 by linarith),neg_zero,zero_add]

theorem guide_right_top (h : Ramp u m) : guide u m 1 = 1 := by
  rw [guide_right zero_le_one,h.full _ (by norm_num),one_mul,← row,east_mark]

theorem guide_walk (h : Ramp u m) : Walk (guide u m) id := by
  refine ⟨(guide_cont h).continuousOn,continuousOn_id,?_,rfl,guide_right_top h,rfl,?_⟩
  · rw [guide_left h (by norm_num),west_mark]
  intro t ht
  refine ⟨?_,show t ∈ strip from ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  rcases le_total t 0 with he|he
  · rw [guide_left h he];exact west_in _
  have hb : |guide u m t| ≤ 1 := by
    rw [guide_right he,abs_mul,abs_of_nonneg (h.unit t).1]
    exact (mul_le_of_le_one_right (h.unit t).1 (centre_bound _ _)).trans (h.unit t).2
  exact ⟨by linarith [(abs_le.mp hb).1],by linarith [(abs_le.mp hb).2]⟩

theorem guide_above (h : Ramp u m) (t : ℝ) (ht : t ∈ times) :
    400 ≤ bank u (guide u m t,id t) := by
  change 400 ≤ bank u (guide u m t,t)
  rcases le_or_gt t 0 with he|he
  · rw [guide_left h he,bank,west_top _ he]
    exact bridge ht
  rw [guide_right he.le]
  rcases (h.unit t).2.eq_or_lt with h₁|h₁
  · rw [h₁,one_mul,← row,bank,east_top _ he.le]
    exact bridge ht
  have hs : t < 1/64 := lt_of_not_ge fun h' => h₁.ne (h.full t h')
  apply step_band ⟨he,hs.le⟩
  have hb : |centre u t| ≤ gain u/8 := by
    rw [centre,smoothTransition.zero_of_nonpos (show 2*t-1 ≤ 0 by linarith),
      zero_add,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8),abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (smoothTransition.le_one _))]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _
      (smoothTransition.nonneg _))).trans (wave_bound _ _)
  rw [abs_sub_comm,← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁.le)]
  refine (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h₁.le)).trans ?_
  rw [← mul_div_assoc]
  exact h.safe t ⟨he,hs.le⟩ h₁

theorem limiting_ramp (hu : gain u ≤ 1/2) :
    Ramp u (fun t => min 1 (max 0 (64*t))) := by
  refine ⟨by fun_prop,fun t ht => ?_,fun t => ?_,fun t ht => ?_,fun t ht _ => ?_⟩
  · rw [max_eq_left (by linarith),min_eq_right zero_le_one]
  · exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  · exact min_eq_left (le_max_of_le_right (by linarith))
  rw [max_eq_right (by linarith [ht.1]),min_eq_right (by linarith [ht.2])]
  nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-64*t by linarith [ht.2])]

theorem can_cross (hu : gain u ≤ 1/2) : 400 ∈ floors (terrain u) := by
  rw [terrain,move_floors,move_floors]
  have h := limiting_ramp hu
  exact ⟨_,_,guide_walk h,guide_above h⟩


def lead (u : ℝ) := (1/2-gain u)/64
def chosen (u y : ℝ) := S (y/lead u - 1)

theorem lead_pos (hu : gain u < 1/2) : 0 < lead u :=
  div_pos (sub_pos.mpr hu) (by norm_num)

theorem early (hu : gain u < 1/2) (he : y ≤ lead u) : chosen u y = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one (lead_pos hu)).mpr he))

theorem chosen_ramp (hu : gain u < 1/2) : Ramp u (chosen u) := by
  have hp := lead_pos hu
  have hl (t : ℝ) (h : 2*lead u ≤ t) : chosen u t = 1 :=
    smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hp).mpr h])
  refine ⟨by unfold chosen;fun_prop,fun _ ht => early hu (ht.trans hp.le),
    fun _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,
    fun t ht => hl t ?_,fun t _ hm => ?_⟩
  · unfold lead;linarith [(gain_bound u).1]
  have hb : t < 2*lead u := lt_of_not_ge fun h => hm.ne (hl t h)
  unfold lead at hb
  have hs : 0 ≤ chosen u t := smoothTransition.nonneg _
  linarith [mul_nonneg hs (gain_bound u).1]

theorem smooth_guide (hu : gain u < 1/2) : ContDiff ℝ ∞ (guide u (chosen u)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    have hc : ContDiff ℝ ∞ west := by unfold west;fun_prop
    apply hc.contDiffAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (lead_pos hu)] with r hr
    rw [guide,early hu (le_of_lt hr),zero_mul,add_zero]
  have hc : ContDiff ℝ ∞ west := by unfold west;fun_prop
  exact hc.contDiffAt.add ((show ContDiff ℝ ∞ (chosen u) by
    unfold chosen;fun_prop).contDiffAt.mul (centre_limit u ht))

theorem finite_route (hu : gain u < 1/2) : ∃ d, Detour.crosses (terrain u) 400 d := by
  have h := chosen_ramp hu
  have ht : ContDiff ℝ ∞ (fun t => (guide u (chosen u) t,id t)) :=
    (smooth_guide hu).prodMk contDiff_id
  exact move_smooth (wrap.thenMap across) (guide_walk h) (guide_above h) ht

end Water.Thread
