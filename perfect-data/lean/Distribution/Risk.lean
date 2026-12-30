import Missing.Combined

/-! A radius is the least admissible *uniform bound*. No adversary is
assumed to attain an endpoint. Measurements are of horizontal area. -/
open Set Filter Topology MeasureTheory Paired
noncomputable section
namespace Distribution
open Missing Paired.Sard

def guarantee (B : Set ℝ) (c r : ℝ) : Prop := ∀ t ∈ B, |t-c| ≤ r

def optimal (B : Set ℝ) (c r : ℝ) : Prop :=
  guarantee B c r ∧ ∀ a s, guarantee B a s → r ≤ s

private theorem lower {B : Set ℝ} {a b c r : ℝ} (ha : a ∈ closure B)
    (hb : b ∈ closure B) (h : guarantee B c r) : b-a ≤ 2*r := by
  have hs : closure B ⊆ {x | |x-c| ≤ r} :=
    closure_minimal h (isClosed_le (continuous_id.sub continuous_const).abs continuous_const)
  have h1 := abs_le.mp (show |a-c| ≤ r from hs ha)
  have h2 := abs_le.mp (show |b-c| ≤ r from hs hb)
  linarith

theorem exact_radius : optimal (range level) 425 25 := by
  constructor
  · rintro _ ⟨n,rfl⟩
    have hu : level n ≤ 450 := by
      rw [level_eq]
      have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) (n := n)
      linarith
    exact abs_le.mpr ⟨by linarith [level_gt n],by linarith⟩
  · intro a s hs
    have hi : (450:ℝ) ∈ range level := ⟨0,by norm_num [level]⟩
    linarith [lower in_closure (subset_closure hi) hs]

theorem interior_radius : optimal (Ioo (0:ℝ) 800) 400 400 := by
  constructor
  · rintro x ⟨h1,h2⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro a s hs
    have he : closure (Ioo (0:ℝ) 800) = Icc (0:ℝ) 800 := closure_Ioo (by norm_num)
    have h0 : (0:ℝ) ∈ closure (Ioo (0:ℝ) 800) := by rw [he];norm_num
    have h8 : (800:ℝ) ∈ closure (Ioo (0:ℝ) 800) := by rw [he];norm_num
    linarith [lower h0 h8 hs]

/-- The same terrain and the same units in both claims. A threshold
list can be empty. No common derivative budget is imposed. -/
theorem survey_radii :
    ∃ g : Plane → ℝ, LocalTerrain g ∧ bestPass g = 450 ∧
      optimal {s | ∃ f, LocalTerrain f ∧ Measure.map f ground = Measure.map g ground ∧
        bestPass f = s} 425 25 ∧
      ∀ S : Finset ℝ, optimal {s | ∃ f, LocalTerrain f ∧
        (∀ z ∈ S, aboveArea f z = aboveArea g z) ∧ bestPass f = s} 400 400 := by
  obtain ⟨g,hg,hb,he,_,hfin,_⟩ := one_survey
  refine ⟨g,hg,hb,?_,fun S => ?_⟩
  · have eq : {s | ∃ f, LocalTerrain f ∧ Measure.map f ground = Measure.map g ground ∧
        bestPass f = s} = range level := by
      ext s
      simpa only [mem_setOf_eq,mem_range,level,eq_comm] using he s
    rw [eq]
    exact exact_radius
  · have eq : {s | ∃ f, LocalTerrain f ∧ (∀ z ∈ S, aboveArea f z = aboveArea g z) ∧
        bestPass f = s} = Ioo (0:ℝ) 800 := by
      ext s
      constructor
      · rintro ⟨f,hf,_,rfl⟩
        obtain ⟨v,hv,_,_,hvf⟩ := local_representative hf
        rw [← show bestPass v = bestPass f from congrArg sSup hvf]
        exact pass_inside hv
      · intro hs
        obtain ⟨f,hf,hb',hf'⟩ := hfin S s hs
        exact ⟨f,hf,hf',hb'⟩
    rw [eq]
    exact interior_radius

end Distribution
