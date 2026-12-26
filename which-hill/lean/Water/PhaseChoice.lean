import Water.SyncRows

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! Choose small positive phases. All the limiting centres will be
positive except at 99, and below the lateral exit value when that
is positive. Fast centres will lie strictly below slow ones. -/

variable {U : Set ℝ}

def aim (a d u : ℝ) :=
  if u < 99 then RootRidge.gain u * sin a /16 else waveAt u d

theorem slow_pos (ha : 0 < sin a) (hu : u < 99) : 0 < RootRidge.gain u * sin a /16 := by
  have hp : 0 < RootRidge.gain u := smoothTransition.pos_of_pos (sub_pos.mpr hu)
  positivity

theorem small_phases (hf : U.Finite) (c : ℝ) :
    ∃ a d : ℝ, 0 < sin a ∧ d ∈ Ioo 0 (π/200) ∧
      (∀ u ∈ U, 0 < c → aim a d u < c) ∧
      ∀ u ∈ U, ∀ v ∈ U, u < 99 → 99 ≤ v → aim a d v < aim a d u := by
  have ha : ∃ a, 0 < sin a ∧ (0 < c → sin a ≤ c) := by
    by_cases hc : 0 < c
    · let a := min (π/2) c
      have hh : 0 < a := lt_min (by positivity) hc
      exact ⟨a,sin_pos_of_pos_of_lt_pi hh
        ((min_le_left _ _).trans_lt (by linarith [pi_pos])),fun _ =>
          (sin_le hh.le).trans (min_le_right _ _)⟩
    exact ⟨π/2,by rw [sin_pi_div_two];norm_num,fun h => (hc h).elim⟩
  obtain ⟨a,ha,hac⟩ := ha
  have hq (u : ℝ) : Tendsto (fun d => waveAt u d) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun d => waveAt u d) := by unfold waveAt;fun_prop
    simpa [waveAt] using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hb : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ u ∈ U, 0 < c → aim a d u < c := by
    refine hf.eventually_all.mpr (fun u _ => ?_)
    by_cases hc : 0 < c
    · filter_upwards [(hq u).eventually_lt_const hc] with d hd _
      unfold aim
      split
      · nlinarith [(RootRidge.gain_bound u).2,hac hc]
      exact hd
    exact Eventually.of_forall fun _ h => (hc h).elim
  have hl : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ u ∈ U, ∀ v ∈ U, u < 99 → 99 ≤ v →
      aim a d v < aim a d u := by
    refine hf.eventually_all.mpr fun u _ => hf.eventually_all.mpr fun v _ => ?_
    by_cases hu : u < 99
    · filter_upwards [(hq v).eventually_lt_const (slow_pos ha hu)] with d hd _ hv
      rwa [aim,aim,if_pos hu,if_neg hv.not_gt]
    exact Eventually.of_forall fun _ h => (hu h).elim
  obtain ⟨d,hd,hm,hn⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo (0:ℝ) (π/200) from
    Ioo_mem_nhdsGT (by positivity)).and (hb.and hl)).exists
  exact ⟨a,d,ha,hd,hm,hn⟩


theorem rising (hu : u ∈ Icc (97:ℝ) 100) (hd : d ∈ Ioo (0:ℝ) (π/200)) :
    0 < d*u ∧ d*u < π/2 := by
  exact ⟨mul_pos hd.1 (by linarith [hu.1]),by nlinarith [hu.2,hd.1,hd.2]⟩

theorem fast_increasing (hu : u ∈ Icc (99:ℝ) 100) (hv : v ∈ Icc (99:ℝ) 100)
    (hd : d ∈ Ioo (0:ℝ) (π/200)) (h : u < v) : waveAt u d < waveAt v d := by
  obtain ⟨hx,hy⟩ := rising (show u ∈ Icc (97:ℝ) 100 from ⟨by linarith [hu.1],hu.2⟩) hd
  obtain ⟨hx',hy'⟩ := rising (show v ∈ Icc (97:ℝ) 100 from ⟨by linarith [hv.1],hv.2⟩) hd
  have hm : Thread.gain u ≤ Thread.gain v :=
    smoothTransition.monotone (sub_le_sub_right h.le 99)
  have hg : 0 < Thread.gain v := smoothTransition.pos_of_pos (sub_pos.mpr (hu.1.trans_lt h))
  have hs := strictMonoOn_sin
    (show d*u ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hy.le⟩)
    (show d*v ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hy'.le⟩)
    (mul_lt_mul_of_pos_left h hd.1)
  have hp := sin_pos_of_pos_of_lt_pi hx (by linarith)
  exact div_lt_div_of_pos_right
    ((mul_le_mul_of_nonneg_right hm hp.le).trans_lt (mul_lt_mul_of_pos_left hs hg))
    (by norm_num : (0:ℝ) < 8)

theorem aim_positive (hu : u ∈ Icc (97:ℝ) 100) (ha : 0 < sin a)
    (hd : d ∈ Ioo (0:ℝ) (π/200)) :
    0 ≤ aim a d u ∧ (u ≠ 99 → 0 < aim a d u) := by
  rcases lt_trichotomy u 99 with h|h|h
  · rw [aim,if_pos h]
    exact ⟨(slow_pos ha h).le,fun _ => slow_pos ha h⟩
  · subst u
    simp [aim,waveAt,Thread.gain]
  rw [aim,if_neg h.le.not_gt]
  have hh := fast_increasing (by norm_num : (99:ℝ) ∈ Icc (99:ℝ) 100) ⟨h.le,hu.2⟩ hd h
  rw [show waveAt 99 d=0 by simp [waveAt,Thread.gain]] at hh
  exact ⟨hh.le,fun _ => hh⟩

theorem aim_total (hu : u ∈ Icc (97:ℝ) 100) (hv : v ∈ Icc (97:ℝ) 100)
    (h : u < v) (ha : 0 < sin a) (hd : d ∈ Ioo (0:ℝ) (π/200))
    (hc : 0 < c → aim a d u < c) (hc' : 0 < c → aim a d v < c) :
    2*c ≠ aim a d u + aim a d v := by
  by_cases hp : 0 < c
  · linarith [hc hp,hc' hp]
  obtain ⟨h₁,h₂⟩ := aim_positive hu ha hd
  obtain ⟨h₃,h₄⟩ := aim_positive hv ha hd
  by_cases he : u = 99
  · linarith [h₄ (by linarith)]
  linarith [h₂ he]

end Water.Track
