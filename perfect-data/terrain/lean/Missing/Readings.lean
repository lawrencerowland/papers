import Missing.Test

/-! Two measurements with a positive error tolerance. The candidate terrain
need not reproduce the rest of the survey. Only the two open upper rays are
read. The difference is exactly the area of a half-open band, even at atoms. -/
noncomputable section
open Filter MeasureTheory Set Topology Metric
open scoped ContDiff
namespace Missing
open Paired Paired.Sard

theorem ground_finite : IsFiniteMeasure ground := by
  rw [ground,square_eq]
  exact isFiniteMeasure_restrict.mpr frame_compact.measure_ne_top

def sparseAt (μ : Measure ℝ) (m : ℝ) : Prop :=
  (∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, μ.real (Ioo (m-t) m) ≤ K*t) ∧
  Tendsto (fun t => μ.real (Ico m (m+t)) / Real.sqrt t) (𝓝[>] 0) (𝓝 0)

variable {m H r : ℝ} {μ : Measure ℝ}

private theorem difference (ν : Measure ℝ) [IsFiniteMeasure ν] {l u : ℝ}
    (h : l < u) : ν.real (Ioc l u) = ν.real (Ioi l) - ν.real (Ioi u) := by
  rw [← Ioi_diff_Ioi]
  exact measureReal_diff (Ioi_subset_Ioi h.le) measurableSet_Ioi

private theorem band_gap [IsFiniteMeasure μ] (hm : m ∈ Ioo (0:ℝ) 800)
    (hs : sparseAt μ m) (hH : 0 < H) (hr : 0 < r) :
    ∃ l ∈ Ioo (m-r) m, ∃ u ∈ Ioo m (m+r), ∃ η : ℝ, 0 < η ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ f, Admissible f → bounded f H → |bestPass f - m| < δ →
        μ.real (Ioc l u) + 2*η < (Measure.map f ground).real (Ioc l u) := by
  letI := ground_finite
  obtain ⟨⟨K,hK⟩,hhi⟩ := hs
  let d := min (m/4) ((800-m)/2)
  have hd : 0 < d := lt_min (by linarith [hm.1]) (by linarith [hm.2])
  have h₁ : d ≤ m/4 := min_le_left _ _
  have h₂ : d ≤ (800-m)/2 := min_le_right _ _
  let A := 2*(|K|+3)
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨C,hC,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and (uniform_bands hd hH hA)).exists
  have ht : Tendsto (fun ε : ℝ => 2*ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Continuous (fun ε : ℝ => 2*ε) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with ε he using
      mul_pos (by norm_num) (show 0 < ε from he)
  have ht' : Tendsto (fun ε : ℝ => (C+1)*ε^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun ε : ℝ => (C+1)*ε^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
  obtain ⟨ε,he,hquiet,hl,hu⟩ := (hb.and ((ht.eventually
    (quiet hK hhi (show 0 < C+1 by positivity))).and
      ((ht.eventually (Ioo_mem_nhdsGT hr)).and (ht'.eventually (gt_mem_nhds hr))))).exists
  change 2*ε ∈ Ioo (0:ℝ) r at hl
  change (C+1)*ε^2 < r at hu
  have hε : 0 < ε := by linarith [hl.1]
  let l := m-2*ε
  let u := m+(C+1)*ε^2
  have hl' : l ∈ Ioo (m-r) m := ⟨by unfold l; linarith [hl.2],sub_lt_self _ hl.1⟩
  have hu' : u ∈ Ioo m (m+r) :=
    ⟨lt_add_of_pos_right _ (by positivity),add_lt_add_left hu _⟩
  have hq : μ.real (Ioc l u) < (|K|+2)*(2*ε) := by
    refine lt_of_le_of_lt (measureReal_mono ?_) hquiet
    intro z hz
    have hbig : u < m+(C+1)*(2*ε)^2 := by
      unfold u
      apply add_lt_add_left
      exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
    exact ⟨hz.1,hz.2.trans_lt hbig⟩
  refine ⟨l,hl',u,hu',ε,hε,min d (min ε (ε^2)),by positivity,?_⟩
  intro f h hf hδ
  obtain ⟨hs',ha⟩ := lt_min_iff.mp hδ
  obtain ⟨hv,hw⟩ := lt_min_iff.mp ha
  have hpass := (he f h hf (bestPass f) (by linarith [(abs_lt.mp hs').1])
      (by linarith [(abs_lt.mp hs').2]) rfl).1
  have hsub : Ioo (bestPass f-ε) (bestPass f+C*ε^2) ⊆ Ioc l u := by
    intro z hz
    constructor
    · unfold l
      linarith [hz.1,(abs_lt.mp hv).1]
    · unfold u
      linarith [hz.2,(abs_lt.mp hw).2]
  refine lt_of_lt_of_le ?_ (hpass.trans (measureReal_mono hsub))
  unfold A
  linarith

/-- Two levels of the survey suffice. The levels and both tolerances are
chosen before the competing hill. A competing hill only needs to reproduce
two area readings to this accuracy. No equality of whole laws is assumed. -/
theorem two_readings [IsFiniteMeasure μ] (hm : m ∈ Ioo (0:ℝ) 800)
    (hs : sparseAt μ m) (hH : 0 < H) (hr : 0 < r) :
    ∃ l ∈ Ioo (m-r) m, ∃ u ∈ Ioo m (m+r), ∃ η : ℝ, 0 < η ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ f, LocalTerrain f → |bestPass f-m| < δ →
        |(Measure.map f ground).real (Ioi l) - μ.real (Ioi l)| ≤ η →
        |(Measure.map f ground).real (Ioi u) - μ.real (Ioi u)| ≤ η →
        ∃ p ∈ Sard.inner, H < ‖fderiv ℝ (fderiv ℝ f) p‖ := by
  letI := ground_finite
  obtain ⟨l,hl,u,hu,η,hη,δ,hδ,hgap⟩ := band_gap hm hs hH hr
  refine ⟨l,hl,u,hu,η,hη,δ,hδ,?_⟩
  intro f hf hpass hlow hhigh
  obtain ⟨g,hg,he,heμ,hefloor⟩ := local_representative hf
  have hbg : bestPass g = bestPass f := congrArg sSup hefloor
  have hbad : ¬ bounded g H := by
    intro hb
    have hg' := hgap g hg hb (by rwa [hbg])
    have hlu := hl.2.trans hu.1
    rw [heμ,difference μ hlu,difference _ hlu] at hg'
    linarith only [hg',(abs_le.mp hlow).2,(abs_le.mp hhigh).1]
  unfold bounded at hbad
  push_neg at hbad
  obtain ⟨p,hp,hg'⟩ := hbad
  have he' : g =ᶠ[𝓝 p] f := he.eventuallyEq.filter_mono
    (le_principal_iff.mpr (mem_of_superset (inner_open.mem_nhds hp) inner_sub))
  exact ⟨p,hp,by rwa [← (he'.fderiv (𝕜 := ℝ)).fderiv_eq]⟩

/-- Uniform impossibility of a Hessian bound, even if the witnesses
are chosen afresh at each step. -/
theorem all_sequences [IsFiniteMeasure μ] (hm : m ∈ Ioo (0:ℝ) 800) (hs : sparseAt μ m)
    {F : ℕ → Plane → ℝ} (hf : ∀ n, LocalTerrain (F n))
    (he : ∀ n, Measure.map (F n) ground = μ)
    (hp : Tendsto (fun n => bestPass (F n)) atTop (𝓝 m)) (hH : 0 < H) :
    ∀ᶠ n : ℕ in atTop, ∃ p ∈ Sard.inner, H < ‖fderiv ℝ (fderiv ℝ (F n)) p‖ := by
  obtain ⟨l,_,u,_,η,hη,δ,hδ,ht⟩ := two_readings hm hs hH one_pos
  filter_upwards [hp.eventually (ball_mem_nhds _ hδ)] with n hn
  rw [Real.dist_eq] at hn
  exact ht _ (hf n) hn (by rw [he,sub_self,abs_zero];exact hη.le)
    (by rw [he,sub_self,abs_zero];exact hη.le)

end Missing
