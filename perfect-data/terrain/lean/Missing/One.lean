import Missing.Variation

/-! One reading cannot do the work of two. The comparison is local in
the height of the instrument. The required width can depend on that height,
but the Hessian bound does not. -/
noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff
namespace Missing
open Paired.Sard Paired.Layout Metric
namespace Single
variable {x y z m t : ℝ} {p : Plane}

theorem open_mass {S : Set Plane} (hs : IsOpen S)
    (hi : p ∈ Sard.inner) (hp : p ∈ S) : 0 < ground.real S := by
  letI := ground_finite
  have hh : 0 < volume (S ∩ Sard.inner) :=
    (hs.inter inner_open).measure_pos _ ⟨p,hp,hi⟩
  refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top ground S)
  rw [ground,square_eq,Measure.restrict_apply hs.measurableSet]
  exact hh.trans_le (measure_mono (inter_subset_inter_right _ inner_sub))

private theorem target {g : Plane → ℝ} (hg : Admissible g) (hm : m ∈ Ioo (0:ℝ) 800) :
    0 < (Measure.map g ground).real (Ioi ((m+800)/2)) ∧
    (Measure.map g ground).real (Ioi (m/2)) < ground.real univ := by
  letI := ground_finite
  have he (u : ℝ) : (Measure.map g ground).real (Ioi u) = ground.real (g ⁻¹' Ioi u) := by
    rw [Measure.real_def,Measure.real_def,Measure.map_apply hg.smooth.continuous.measurable
      measurableSet_Ioi]
  rw [he,he]
  constructor
  · refine open_mass (isOpen_Ioi.preimage hg.smooth.continuous)
      (show ((1:ℝ),(1:ℝ)) ∈ Sard.inner by norm_num [Sard.inner]) ?_
    change (m+800)/2 < g (1,1)
    rw [hg.right]
    linarith [hm.2]
  have hr := hg.rim (2,2) (by norm_num [frame,Prod.le_def]) (by norm_num [Sard.inner])
  have hc : Continuous (fun x => g (x,x)) :=
    hg.smooth.continuous.comp (continuous_id.prodMk continuous_id)
  have hh : ∀ᶠ x in 𝓝[<] (2:ℝ), g (x,x) < m/2 :=
    ((hc.tendsto 2).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show g (2,2) < m/2 by linarith [hm.1]))
  obtain ⟨x,hx,hx'⟩ := (hh.and (Ioo_mem_nhdsLT (by norm_num : (-2:ℝ) < 2))).exists
  have hp := open_mass (isOpen_Iio.preimage hg.smooth.continuous)
    (show (x,x) ∈ Sard.inner from ⟨hx',hx'⟩) (show g (x,x) < m/2 from hx)
  have hs : g ⁻¹' Iio (m/2) ⊆ (g ⁻¹' Ioi (m/2))ᶜ := fun _ h =>
    (show _ < m/2 from h).not_gt
  have ht := hp.trans_le (measureReal_mono hs (measure_ne_top ground _))
  rwa [measureReal_compl (hg.smooth.continuous.measurable measurableSet_Ioi),
    sub_pos] at ht

private theorem bracket {g : Plane → ℝ} (hg : Admissible g) (hm : m ∈ Ioo (0:ℝ) 800) :
    ∃ a b : ℝ, a < b ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ z ∈ ball m ρ, 0 < z ∧
        (Measure.map g ground).real (Ioi z) ∈ Icc (reading m a z) (reading m b z) := by
  letI := ground_finite
  obtain ⟨h₁,h₂⟩ := target hg hm
  obtain ⟨a,ha,ha'⟩ := ((eventually_lt_atBot (0:ℝ)).and
    ((narrow hm).eventually (gt_mem_nhds h₁))).exists
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((wide hm).eventually (lt_mem_nhds h₂))).exists
  refine ⟨a,b,ha.trans hb,mem_nhds_iff.mp ?_⟩
  have ht : m ∈ Ioo (m/2) ((m+800)/2) := by constructor <;> linarith [hm.1,hm.2]
  filter_upwards [isOpen_Ioo.mem_nhds ht,(level_continuous hm a m) (gt_mem_nhds ha'),
      (level_continuous hm b m) (lt_mem_nhds hb')] with z hz hz₁ hz₂
  exact ⟨(half_pos hm.1).trans hz.1,
    le_trans (le_of_lt hz₁) (measureReal_mono (Ioi_subset_Ioi hz.2.le)),
    le_trans (measureReal_mono (Ioi_subset_Ioi hz.1.le)) (le_of_lt hz₂)⟩

theorem match_centre {g : Plane → ℝ} (hg : Admissible g) (hm : m ∈ Ioo (0:ℝ) 800) :
    ∃ t : ℝ, reading m t m = (Measure.map g ground).real (Ioi m) := by
  obtain ⟨a,b,hab,ρ,hρ,hr⟩ := bracket hg hm
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc hab.le (read_continuous hm hm.1).continuousOn
    (hr m (mem_ball_self hρ)).2
  exact ⟨t,ht⟩

/-- The same bound works on an entire interval of heights. Even if a
survey asks for exact equality at one such height, there is an admissible
smooth hill with pass exactly m. This holds for every genuine area survey. -/
theorem one_reading {g : Plane → ℝ} (hg : LocalTerrain g) (hm : m ∈ Ioo (0:ℝ) 800) :
    ∃ H : ℝ, 0 < H ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ z : ℝ, |z-m| < ρ → ∃ f, LocalTerrain f ∧ bounded f H ∧ bestPass f = m ∧
        (Measure.map f ground).real (Ioi z) = (Measure.map g ground).real (Ioi z) := by
  obtain ⟨k,hk,_,he,_⟩ := local_representative hg
  obtain ⟨a,b,hab,ρ,hρ,hr⟩ := bracket hk hm
  obtain ⟨H,hH,hb⟩ := common_bound m a b
  refine ⟨H,hH,ρ,hρ,?_⟩
  intro z hz
  obtain ⟨hp,hz'⟩ := hr z (mem_ball.mpr (by rwa [Real.dist_eq]))
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hab.le (read_continuous hm hp).continuousOn hz'
  have h := admissible hm t
  refine ⟨hill m t,⟨⟨univ,isOpen_univ,subset_univ _,h.smooth.contDiffOn⟩,
    h.rim,h.pos,h.left,h.right,h.maxima⟩,hb t ht,pass hm t,?_⟩
  exact (read_eq m t z).symm.trans (ht'.trans (by rw [he]))

end Single
end Missing
