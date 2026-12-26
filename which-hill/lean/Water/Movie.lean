import Water.FanRule

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Movie
open Paired Paired.Sard

open Last SixCases LocalView Metric

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! The surveyor is allowed to know this entire one-parameter
family in advance. The unknown is the single real number t. -/

def dial (s : ℝ) := 197/2 + 3*s/2
def setting (t : ℝ) := dial (sin t⁻¹)
def film (t : ℝ) : Plane → ℝ :=
  if 0 < t then narrow t (setting t) else reference

theorem opening (ht : t ≤ 0) : film t = reference := if_neg ht.not_gt

theorem initial : film 0 = reference := opening le_rfl

theorem plays (ht : 0 < t) : film t = narrow t (setting t) := if_pos ht

theorem only_time (t : ℝ) : faithful (film t) := by
  rcases le_or_gt t 0 with h|h
  · rw [opening h,← centre_value 1]
    exact keeps zero_lt_one _
  rw [plays h];exact keeps h _

def liftMap (w : Lifted) : Domain :=
  (99+(dial w.1.1.1.1-99)*S (2-w.1.1.2),(w.2,w.1.2.2))

def difference (w : Lifted) :=
  landscape (liftMap w).1 (liftMap w).2-reference (liftMap w).2

theorem good : masked difference := by
  constructor
  · intro w h
    exact sub_eq_zero.mpr (over (liftMap w).1 99 w.1.2.2 h.le)
  intro w h
  have he : (liftMap w).1 = 99 := by
    simp only [liftMap,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le),mul_zero,add_zero]
  rw [difference,he];exact sub_self _

theorem smooth_difference : ContDiff ℝ ∞ difference := by
  have hh : ContDiff ℝ ∞ liftMap := by unfold liftMap dial;fun_prop
  exact (varies.comp hh).sub ((peaks 99).1.smooth.comp hh.snd)

theorem in_motion : ContDiff ℝ ∞ (fun p : Domain => film p.1 p.2) := by
  have he : (fun p : Domain => film p.1 p.2) =
      (fun p : Domain => if 0 < p.1 then difference (point p) else 0) +
        (fun p : Domain => reference p.2) := by
    funext p
    rw [Pi.add_apply]
    split
    next h =>
      rw [plays h,difference,show (liftMap (point p)).2 = p.2 by rfl,sub_add_cancel]
      rfl
    next h => rw [opening (le_of_not_gt h),zero_add]
  rw [he]
  exact (unscaled smooth_difference good).add
    (show ContDiff ℝ ∞ (fun p : Domain => reference p.2) from
      (peaks 99).1.smooth.comp contDiff_snd)

theorem all_settings (hu : u ∈ Icc (97:ℝ) 100) (hd : 0 < d) :
    ∃ t ∈ Ioo (0:ℝ) d, setting t = u := by
  let s := (2*u-197)/3
  obtain ⟨n,hn⟩ := exists_nat_gt ((d⁻¹-arcsin s)/(2*π))
  have he := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp hn
  have ht : d⁻¹ < arcsin s+n*(2*π) := by linarith
  have hp := (inv_pos.mpr hd).trans ht
  refine ⟨_,⟨inv_pos.mpr hp,(inv_lt_comm₀ hp hd).mpr ht⟩,?_⟩
  rw [setting,inv_inv,sin_add_nat_mul_two_pi,
    sin_arcsin (show -1 ≤ s by unfold s;linarith [hu.1]) (by unfold s;linarith [hu.2])]
  unfold dial s
  ring

theorem six_close (hd : 0 < d) (C F D J : Prop) :
    possible C F D J ↔ ∃ t ∈ Ioo (0:ℝ) d, answers (film t) C F D J := by
  refine ⟨fun h => ?_,fun ⟨t,_,ha⟩ => necessary (only_time t).1 ha⟩
  obtain ⟨u,hu,ha⟩ := (exhaustive _ _ _ _).mp h
  obtain ⟨t,ht,he⟩ := all_settings hu hd
  refine ⟨t,ht,?_⟩
  rw [plays ht.1,he,identical ht.1]
  exact ha

end Water.Movie
