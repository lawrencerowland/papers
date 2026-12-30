import Missing.Critical

/-! The exact pass. The vertical barrier bounds every walk while
the graph of the track realises that bound. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

open Paired.Sard Paired.Layout Metric
variable {E : Set ℝ} {x y u v : ℝ}

open TwoSummits

theorem along_track : Walk id track := by
  refine ⟨continuousOn_id,track_smooth.continuous.continuousOn,rfl,track_left,rfl,
    track_right,?_⟩
  intro t ht
  have hh := abs_le.mp (track_abs t)
  exact ⟨⟨by simpa only [id_eq] using (show -2 ≤ t by linarith [ht.1]),
    by simpa only [id_eq] using (show t ≤ 2 by linarith [ht.2])⟩,by linarith,by linarith⟩

namespace Cut
variable {E : Set ℝ} {P : Plan E} (W : Cut P) {p : Plane} {x y u v : ℝ}

theorem barrier (y : ℝ) : W.hill (0,y) ≤ P.Φ W.z := by
  by_cases hc : ((0:ℝ),y) ∈ central
  · rw [W.first_core hc (by norm_num)]
    simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact P.Φ_strict.monotone (W.R_ceiling _)
  have hr : ((0:ℝ),y) ∉ remote := by simp [remote]; norm_num
  rw [(W.outside hc hr).eq_of_nhds]
  have ht : taper 0 * taper y ≤ 1 := mul_le_one₀ (tape_le _) (taper_nonneg _) (tape_le _)
  apply (mul_le_of_le_one_left (P.Φ_pos _).le ht).trans
  apply P.Φ_strict.monotone
  change P.U 0 - (P.D₀*(y-track 0))^2 ≤ W.z
  rw [P.U_near (by norm_num),mul_zero,zero_pow (by decide : 2 ≠ 0)]
  exact (sub_nonpos.mpr (sq_nonneg _)).trans W.zpos.le

theorem route (hx : x ∈ times) : P.Φ W.z ≤ W.hill (x,track x) := by
  have h1 : |x| ≤ 1 := abs_le.mpr hx
  by_cases hc : (x,track x) ∈ central
  · rw [W.central_eq hc]
    apply P.Φ_strict.monotone
    have h : track x = 0 := track_near (central_small hc).1.le
    have hl : W.firstPatch.G (P.nearXY (x,track x)).2 = W.z := by
      change W.R (P.D₀*track x) = _
      rw [h,mul_zero,W.R_zero]
    exact hl.symm.trans_le (W.firstPatch.low _ _ _)
  have hr : (x,track x) ∉ remote := fun h =>
    (by linarith [hx.2] : ¬ 5/4 < x) h.1.1
  have hq : 1/4 ≤ |x| := by
    by_contra! h
    have ht := abs_lt.mp h
    apply hc
    rw [track_near h.le]
    exact ⟨⟨by linarith,ht.2⟩,by norm_num,by norm_num⟩
  have hd : 1 ≤ |P.D₀*x| := by
    rw [abs_mul,abs_of_pos P.Dpos]
    nlinarith [P.wide]
  rw [(W.outside hc hr).eq_of_nhds,P.on_track,Plan.rail,taper_full
    (show |x| ≤ 8/5 by linarith),one_mul]
  exact P.Φ_strict.monotone (W.zle.trans (P.U_axis h1 hd))

theorem pass : bestPass W.hill = P.metres W.z := by
  rw [← P.Φ_core (show W.z ∈ Icc (0:ℝ) 1 from ⟨W.zpos.le,W.zle⟩)]
  apply greatest_pass
  intro r
  constructor
  · rintro ⟨X,Y,hw,hh⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc
      (by norm_num : (-1:ℝ) ≤ 1) hw.1
      (show (0:ℝ) ∈ Icc (X (-1)) (X 1) by rw [hw.2.2.1,hw.2.2.2.2.1]; norm_num)
    have hl := hh t ht
    rw [he] at hl
    exact hl.trans (W.barrier _)
  exact fun hr => ⟨id,track,along_track,fun _ hx => hr.trans (W.route hx)⟩

end Cut

end Missing
