import Water.Surge

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Thread
open Paired Paired.Sard

open Last

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

theorem after_middle {X Y : ℝ → ℝ} (hw : Walk X Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ times, ∃ b ∈ times, s ≤ b ∧ Y s = 0 ∧ 0 < Y b ∧
      ∀ t ∈ Icc s b, |X t-X s| < ε := by
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hw.2.1
    (show (0:ℝ) ∈ Icc (Y (-1)) (Y 1) by rw [hw.2.2.2.1,hw.2.2.2.2.2.1];norm_num)
  let K := {t ∈ times | Y t = 0}
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hw.2.1 continuousOn_const) (fun _ h => h.1)
  obtain ⟨s,⟨hs,h₀⟩,hG⟩ := hk.exists_isGreatest ⟨a,ha,he⟩
  have hy1 := hw.2.2.2.2.2.1
  have h1 : s < 1 := hs.2.lt_of_ne fun h => by subst s;linarith
  obtain ⟨δ,hd,hclose⟩ := Metric.continuousWithinAt_iff.mp (hw.1 s hs) ε hε
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min h1 (lt_add_of_pos_right s hd))
  have hi := (lt_min_iff.mp hb').1.le
  have hl := (lt_min_iff.mp hb').2
  have hpos : 0 < Y b := by
    by_contra! h
    obtain ⟨t,ht,hz⟩ := intermediate_value_Icc hi (hw.2.1.mono (Icc_subset_Icc
      (hs.1.trans hb.le) le_rfl)) (show (0:ℝ) ∈ Icc (Y b) (Y 1) from ⟨h,by linarith⟩)
    exact (hb.trans_le ht.1).not_ge (hG ⟨⟨hs.1.trans (hb.le.trans ht.1),ht.2⟩,hz⟩)
  refine ⟨s,hs,b,⟨hs.1.trans hb.le,hi⟩,hb.le,h₀,hpos,fun t ht => ?_⟩
  have hm : t ∈ times := ⟨hs.1.trans ht.1,ht.2.trans hi⟩
  rw [← Real.dist_eq]
  exact hclose hm (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)];linarith [ht.2])

theorem unavoidable (hu : 63/128 ≤ gain u) : ¬ feasible (bank u) 400 := by
  rintro ⟨X,Y,hw,hf⟩
  let g := fun t => bank u (X t,Y t)
  have h₀ : g (-1) = 800 := by unfold g;rw [hw.2.2.1,hw.2.2.2.1,(valid u).left]
  have hp : ∀ t ∈ times, 400 ≤ g t := by
    intro t ht
    have h : g (-1) - g t ≤ 400 := includes_drop hf ht
    linarith
  obtain ⟨s,hs,w,hw',hsw,hz,hy,hc⟩ := after_middle hw (by norm_num : (0:ℝ)<1/1024)
  have hb : g s ≤ 400 := by
    have he : g s ≤ level (Y s) := below (setting u (Y s)) (X s) (hw.2.2.2.2.2.2 s hs).2
    rwa [hz,pass_row] at he
  have vi (r : ℝ) (hr : r ∈ Ioc (0:ℝ) (Y w)) : ∃ t ∈ Icc s w, Y t = r :=
    intermediate_value_Icc hsw (hw.2.1.mono (Icc_subset_Icc hs.1 hw'.2))
      (show r ∈ Icc (Y s) (Y w) from ⟨hz.trans_le hr.1.le,hr.2⟩)
  have hx : |X s| < 1/16 + 1/1024 - gain u/8 := by
    apply centred (show u ≠ 0 by linarith [large_pos (show 0 < gain u by linarith)]) hy hw hp
    intro r hr
    obtain ⟨t,ht,he⟩ := vi r hr
    exact ⟨t,⟨hs.1.trans ht.1,ht.2.trans hw'.2⟩,he,hc t ht⟩
  have he (t : ℝ) (ht : t ∈ Icc s w) : |X t| ≤ 3/1024 := by
    linarith [hc _ ht,abs_sub_abs_le_abs_sub (X t) (X s)]
  obtain ⟨a,ha,b,hb',hab,hdrop⟩ := falling_pair hu hy
  obtain ⟨t,ht,ht'⟩ := vi b hb'
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc ht.1
    (hw.2.1.mono (Icc_subset_Icc hs.1 (ht.2.trans hw'.2)))
    (show a ∈ Icc (Y s) (Y t) from ⟨hz.trans_le ha.1.le,hab.trans_eq ht'.symm⟩)
  have bad : g t < g r := by
    unfold g
    rw [ht',hr']
    exact hdrop _ _ (he _ ⟨hr.1,hr.2.trans ht.2⟩) (he _ ht)
  exact bad.not_ge (later_rise hf h₀ hb hs.1 hr.1 hr.2 (ht.2.trans hw'.2))

theorem no_optimum (hu : 63/128 ≤ gain u) : ¬ feasible (terrain u) 400 := by
  rw [terrain,move_bills,move_bills]
  exact unavoidable hu

theorem below_edge : ∃ u ∈ Ioo (99:ℝ) (199/2), gain u = 63/128 := by
  have he : gain 99 = 0 := by simp [gain]
  have hc : Continuous gain := by unfold gain;fun_prop
  obtain ⟨u,hu,he'⟩ := intermediate_value_Icc (by norm_num : (99:ℝ) ≤ 199/2)
    hc.continuousOn (show (63/128:ℝ) ∈ Icc (gain 99) (gain (199/2)) by
      rw [he,half_gain];norm_num)
  exact ⟨u,⟨large_pos (by rw [he'];norm_num),(dial_lt u).mp (by rw [he'];norm_num)⟩,he'⟩

theorem strictly_more (hu : 63/128 ≤ gain u) (d : ℝ) :
    feasible (terrain u) d ↔ 400 < d := by
  have hf := actual u
  constructor
  · intro h
    apply lt_of_not_ge
    intro hd
    apply no_optimum hu
    obtain ⟨X,Y,hw,he⟩ := h
    exact ⟨X,Y,hw,fun n τ hm ha hb => (he n τ hm ha hb).trans hd⟩
  intro hd
  obtain ⟨r,hr,X,Y,hw,hb,_⟩ := Down.almost hf (show 800-bestPass (terrain u) < d by
    rw [(fixed_pass u).2];linarith)
  exact ⟨X,Y,hw,fun n τ hm ha hz => (hb n τ hm ha hz).trans hr.le⟩

end Water.Thread
