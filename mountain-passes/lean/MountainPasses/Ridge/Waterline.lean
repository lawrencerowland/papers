import MountainPasses.Ridge.TwoHills

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge.Example

variable {k s : ℝ} {f : ℂ → ℝ}

/-- At waterline 1/2 the mass of the island is its share times 1/2.
Area here is a fraction of the whole disc. -/
theorem fraction (h : PairAt k s f) (a : Bool) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ t, Tree.weights site (share k) (island f a) t = c) :
    area.real (island f a) = c/2 := by
  have hm : (area.restrict (island f a)).map f =
      (volume.restrict (Icc (1/2:ℝ) 1)).withDensity (fun _ => ENNReal.ofReal c) := by
    have hh := h.distribution _ (by norm_num) _ (site_high h a)
    change (area.restrict (island f a)).map f = (volume.restrict (Icc (1/2:ℝ) 1)).withDensity
      (fun t => ENNReal.ofReal (Tree.weights site (share k) (island f a) t)) at hh
    simpa only [he] using hh
  have hx := congrArg (fun μ : Measure ℝ => μ univ) hm
  dsimp only at hx
  rw [Measure.map_apply h.c1.continuous.measurable MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc] at hx
  rw [Measure.real_def,hx,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1-1/2)]
  ring

theorem two (h : PairAt k s f) (hk : k ∈ Ioo (0:ℝ) 1) (hs : s < 1/2) :
    island f false ≠ island f true ∧ area.real (island f false) = k/2 ∧
    area.real (island f true) = (1-k)/2 := by
  refine ⟨mt (same_island h).mp hs.not_ge, fraction h false hk.1.le ?_,
    fraction h true (sub_nonneg.mpr hk.2.le) ?_⟩ <;>
    intro t <;> simp [-one_div,Tree.weights,joined h,hs.not_ge,share]

theorem one (h : PairAt k s f) (hs : 1/2 ≤ s) :
    island f false = island f true ∧ area.real (island f false) = 1/2 := by
  refine ⟨(same_island h).mpr hs,fraction h false zero_le_one ?_⟩
  intro t
  simp [-one_div,Tree.weights,joined h,hs,share]

/-- One continuous family passes from two islands to one at equality.
At every height the total area is unchanged. -/
theorem waterline :
    ∃ F, Family (1/2) F ∧
    let f := F (fun _ => 2/5)
    let g := F (fun _ => 1/2)
    let h := F (fun _ => 3/5)
    law f = law g ∧ law g = law h ∧
    passHeight f (-(1/2)) (1/2) = 2/5 ∧ passHeight g (-(1/2)) (1/2) = 1/2 ∧
    passHeight h (-(1/2)) (1/2) = 3/5 ∧
    island f false ≠ island f true ∧ area.real (island f false) = 1/4 ∧
    area.real (island f true) = 1/4 ∧
    (island g false = island g true ∧ area.real (island g false) = 1/2) ∧
    (island h false = island h true ∧ area.real (island h false) = 1/2) := by
  obtain ⟨F,hF⟩ := family (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by norm_num)
  have hf := hF.2 (2/5) (by norm_num)
  have hg := hF.2 (1/2) (by norm_num)
  have hh := hF.2 (3/5) (by norm_num)
  obtain ⟨hne,ha,hb⟩ := two hf (by norm_num) (by norm_num)
  exact ⟨F,hF,hf.uniform.trans hg.uniform.symm,hg.uniform.trans hh.uniform.symm,
    walk hf,walk hg,walk hh,hne,ha.trans (by norm_num),hb.trans (by norm_num),
    one hg le_rfl,one hh (by norm_num)⟩

/-- Swapping the two shares swaps the island areas. This also tests
the use of named leaves in the component law. -/
theorem swapped :
    ∃ f g, PairAt (1/3) (2/5) f ∧ PairAt (2/3) (2/5) g ∧ law f = law g ∧
      passHeight f (-(1/2)) (1/2) = passHeight g (-(1/2)) (1/2) ∧
      area.real (island f false) = 1/6 ∧ area.real (island f true) = 1/3 ∧
      area.real (island g false) = 1/3 ∧ area.real (island g true) = 1/6 := by
  obtain ⟨F,hF⟩ := family (show (1/3:ℝ) ∈ Ioo (0:ℝ) 1 by norm_num)
  obtain ⟨G,hG⟩ := family (show (2/3:ℝ) ∈ Ioo (0:ℝ) 1 by norm_num)
  have hf := hF.2 (2/5) (by norm_num)
  have hg := hG.2 (2/5) (by norm_num)
  obtain ⟨_,ha,hb⟩ := two hf (by norm_num) (by norm_num)
  obtain ⟨_,hc,hd⟩ := two hg (by norm_num) (by norm_num)
  exact ⟨_,_,hf,hg,hf.uniform.trans hg.uniform.symm,(walk hf).trans (walk hg).symm,
    ha.trans (by norm_num),hb.trans (by norm_num),hc.trans (by norm_num),hd.trans (by norm_num)⟩

end MountainPasses.Ridge.Example
