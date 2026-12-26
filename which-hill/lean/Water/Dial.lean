import Water.Shift

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Echo
open Paired Paired.Sard

open Last Thread

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


theorem smaller_test (hu : 0 < u) (h : u ≤ v) (ha : radius v < 1/16) (ht : test v) :
    test u := by
  intro t
  have hv := (radius_box u).1
  have hw := radius_mono h
  have he := abs_sin_le_one t
  have hi := abs_nonneg (sin t)
  have hd : radius v*|sin t| < 1/16 :=
    (mul_le_of_le_one_right (radius_box v).1 he).trans_lt ha
  refine le_trans ?_ (le_trans (ht t) (one_div_le_one_div_of_le (by positivity)
    (by linarith : 4*u ≤ 4*v)))
  exact mul_le_mul (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
    (logSlope_mono (mul_nonneg hv hi) (mul_le_mul_of_nonneg_right hw hi) hd)
      (logSlope_nn (mul_nonneg hv hi)) (mul_nonneg (radius_box _).1 (abs_nonneg _))

theorem smaller (hu : 99 ≤ u) (h : u ≤ v) (hf : feasible (terrain v) 400) :
    feasible (terrain u) 400 := by
  obtain ⟨ha,ht⟩ := feasible_test (hu.trans h) hf
  exact (feasibility hu).mpr ⟨(radius_mono h).trans_lt ha,smaller_test (by linarith) h ha ht⟩

theorem small_test (hu : 0 < u) (ha : radius u ≤ 1/32)
    (hc : radius u * logSlope (1/32) * (4*u) ≤ 1) : test u := by
  intro t
  have hp := (radius_box u).1
  have he : radius u*|sin t| ≤ 1/32 :=
    (mul_le_of_le_one_right hp (abs_sin_le_one _)).trans ha
  exact le_trans (mul_le_mul (mul_le_of_le_one_right hp (abs_cos_le_one _))
    (logSlope_mono (by positivity) he (by norm_num))
    (logSlope_nn (by positivity)) hp) ((le_div_iff₀ (by positivity)).mpr hc)

theorem early_dial (hb : 99 < b) : ∃ u ∈ Ioo (99:ℝ) b, feasible (terrain u) 400 := by
  have he : radius 99 = 0 := by simp [radius,gain]
  have h₁ : Continuous radius := radius_smooth.continuous
  have h₂ : Continuous (fun u => radius u * logSlope (1/32) * (4*u)) := by fun_prop
  have ha : ∀ᶠ u in 𝓝[>] (99:ℝ), radius u < 1/32 :=
    h₁.continuousWithinAt.eventually (gt_mem_nhds (by rw [he];norm_num))
  have hc : ∀ᶠ u in 𝓝[>] (99:ℝ), radius u * logSlope (1/32) * (4*u) < 1 :=
    h₂.continuousWithinAt.eventually (gt_mem_nhds (by simp [he]))
  obtain ⟨u,hu,ht,ho⟩ := ((show ∀ᶠ u in 𝓝[>] (99:ℝ), u ∈ Ioo (99:ℝ) b from
    Ioo_mem_nhdsGT hb).and (ha.and hc)).exists
  exact ⟨u,hu,(feasibility hu.1.le).mpr ⟨by linarith,small_test
    (by linarith [hu.1]) ht.le ho.le⟩⟩

theorem earlier_closed (hb : b < 199/2) :
    IsCompact {u ∈ Icc (99:ℝ) b | feasible (terrain u) 400} := by
  let K := Icc (99:ℝ) b
  have hc (t : ℝ) : ContinuousOn (fun u => profile u 0 t) K := by
    unfold profile osc
    have hh := radius_smooth.continuous
    have hv := bump_smooth.continuous
    fun_prop (disch := intro r hr;have : 99 ≤ r := hr.1;linarith)
  let J (s t : ℝ) := {u ∈ K | profile u 0 t ≤ profile u 0 s}
  have he : {u ∈ Icc (99:ℝ) b | feasible (terrain u) 400} =
      K ∩ ⋂ s : ℝ, ⋂ t : ℝ, ⋂ _ : s ≤ t, J s t := by
    ext u
    simp only [mem_setOf_eq,mem_inter_iff,mem_iInter,J]
    constructor
    · rintro ⟨hu,ht⟩
      exact ⟨hu,fun s t h => ⟨hu,((criterion hu.1).mp ht).2 h⟩⟩
    rintro ⟨hu,ht⟩
    exact ⟨hu,(criterion hu.1).mpr ⟨hu.2.trans_lt hb,fun s t h => (ht s t h).2⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_iInter fun s =>
    isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_Icc.isClosed_le (hc t) (hc s))


def cutoff := sSup {u | feasible (terrain u) 400}

theorem endpoint : cutoff ∈ Ioo (99:ℝ) (199/2) ∧
    IsGreatest {u | feasible (terrain u) 400} cutoff := by
  obtain ⟨b,hb,he⟩ := below_edge
  obtain ⟨v,hv,hv'⟩ := early_dial hb.1
  obtain ⟨a,⟨ha,hf⟩,hm⟩ := (earlier_closed hb.2).exists_isGreatest
    ⟨v,Ioo_subset_Icc_self hv,hv'⟩
  have hg : IsGreatest {u | feasible (terrain u) 400} a := by
    refine ⟨hf,fun u h => ?_⟩
    rcases le_total u 99 with hu|hu
    · exact hu.trans ha.1
    have hl : u ≤ b := le_of_not_ge fun h' => no_optimum he.ge (smaller hb.1.le h' h)
    exact hm ⟨⟨hu,hl⟩,h⟩
  rw [cutoff,hg.csSup_eq]
  exact ⟨⟨hv.1.trans_le (hg.2 hv'),ha.2.trans_lt hb.2⟩,hg⟩

theorem exact_cutoff (u : ℝ) : feasible (terrain u) 400 ↔ u ≤ cutoff := by
  refine ⟨fun h => endpoint.2.2 h,fun h => ?_⟩
  rcases le_total u 99 with he|he
  · rw [still he,← still (le_refl 99)]
    exact optimum_feasible Thread.straight
  exact smaller he h endpoint.2.1

theorem smooth_cutoff (u : ℝ) : optimum (terrain u) ↔ u ≤ cutoff := by
  constructor
  · exact fun h => (exact_cutoff u).mp (optimum_feasible h)
  intro h
  rcases le_total u 99 with he|he
  · rw [still he,← still (le_refl 99)]
    exact Thread.straight
  exact smooth_follows he ((exact_cutoff u).mpr h)

theorem cost_set (u d : ℝ) : feasible (terrain u) d ↔ 400 < d ∨ d = 400 ∧ u ≤ cutoff := by
  have ha := actual u
  have hs := (fixed_pass u).2
  constructor
  · intro h
    have hd := le_csSup (floors_bdd _) (walk_floor ha h)
    change 800-d ≤ bestPass (terrain u) at hd
    rw [hs] at hd
    rcases (show 400 ≤ d by linarith).eq_or_lt with h'|h'
    · subst d
      exact Or.inr ⟨rfl,(exact_cutoff u).mp h⟩
    exact Or.inl h'
  rintro (h|⟨rfl,h⟩)
  · obtain ⟨_,hr,X,Y,hw,hb,_⟩ := Down.almost ha (show 800-bestPass (terrain u) < d by linarith)
    exact ⟨X,Y,hw,fun n τ hm h₀ h₁ => (hb n τ hm h₀ h₁).trans hr.le⟩
  exact (exact_cutoff u).mpr h

/-- The lower transition includes its endpoint. The next one is
inclusive for continuous crossings and strict for finite length. -/
theorem sharp_transitions :
    cutoff ∈ Ioo (99:ℝ) (199/2) ∧
    (∀ u ∈ Icc (99:ℝ) 100, (u ≤ cutoff ↔ radius u < 1/16 ∧ test u)) ∧
    (∀ u, (optimum (terrain u) ↔ u ≤ cutoff) ∧
      (∀ d, feasible (terrain u) d ↔ 400 < d ∨ d = 400 ∧ u ≤ cutoff) ∧
      (finiteAt (terrain u) 400 ↔ u < 199/2) ∧
      (400 ∈ floors (terrain u) ↔ u ≤ 199/2)) :=
  ⟨endpoint.1,fun u hu => (exact_cutoff u).symm.trans (feasibility hu.1),
    fun u => ⟨smooth_cutoff u,cost_set u,finite_iff u,crossing_iff u⟩⟩

end Water.Echo
