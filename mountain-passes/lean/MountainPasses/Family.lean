import MountainPasses.Law
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal

namespace MountainPasses

instance disc_compactSpace : CompactSpace disc := isCompact_iff_compactSpace.mp disc_compact

/-! §3, fixed law. No simultaneous bound on the moduli or on their multiplicative
constants is required. The exceptional set depends only on μ. -/

/-- All possible interior pass heights at this law, even allowing the two summits and
the divergent modulus to vary. -/
def possible (μ : Measure ℝ) : Set ℝ :=
  {s | ∃ (f : ℂ → ℝ) (ω : ℝ → ℝ) (P Q : ℂ), law f = μ ∧ Modulus ω ∧ osgood ω = ⊤ ∧
    Regular ω f ∧ InteriorPass f P Q s}

theorem possible_subset (μ : Measure ℝ) : possible μ ⊆ exceptional μ := by
  rintro s ⟨f,ω,P,Q,rfl,hw,hdiv,hf,hp⟩
  exact infinite_density hf hw hdiv hp

theorem fixed_law_null (μ : Measure ℝ) [IsFiniteMeasure μ] : volume (possible μ) = 0 :=
  measure_mono_null (possible_subset μ) (exceptional_null μ)

/-- On the uniform law every open symmetric band has average at most one. -/
theorem uniform_density_le (s : ℝ) {ε : ℝ} (he : 0 < ε) :
    density (volume.restrict (Icc 0 1)) s ε ≤ 1 := by
  rw [density, div_le_iff₀ (by positivity : 0 < 2 * ε), one_mul,
    Measure.real_def, Measure.restrict_apply measurableSet_ball]
  have h := ENNReal.toReal_mono (show volume (ball s ε) ≠ ⊤ by
    rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
      (measure_mono (show ball s ε ∩ Icc 0 1 ⊆ ball s ε from inter_subset_left))
  rwa [Real.volume_ball, ENNReal.toReal_ofReal (by positivity)] at h

theorem uniform_no_pass : possible (volume.restrict (Icc 0 1)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  have hd : Tendsto (density (volume.restrict (Icc 0 1)) s) (𝓝[>] 0) atTop :=
    possible_subset _ hs
  obtain ⟨ε,hε,hε'⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (hd.eventually (eventually_gt_atTop 1))).exists
  exact hε'.not_ge (uniform_density_le s hε)

/-- Ambient representative for intrinsic continuous maps, only used on D or its interior. -/
def onPlane (F : C(disc, ℝ)) (z : ℂ) : ℝ := by
  classical
  exact if hz : z ∈ disc then F ⟨z,hz⟩ else 0

theorem onPlane_apply (F : C(disc, ℝ)) (z : ℂ) (hz : z ∈ disc) :
    onPlane F z = F ⟨z,hz⟩ := by simp [onPlane,hz]

theorem onPlane_cont (F : C(disc, ℝ)) : ContinuousOn (onPlane F) disc := by
  rw [continuousOn_iff_continuous_restrict]
  have he : disc.restrict (onPlane F) = F := by
    funext z
    exact onPlane_apply F z z.property
  rw [he]
  exact F.continuous

def passMap (P Q : ℂ) (F : C(disc, ℝ)) := passHeight (onPlane F) P Q

theorem passMap_lipschitz {P Q : ℂ} (hp : P ∈ disc) (hq : Q ∈ disc) :
    LipschitzWith 1 (passMap P Q) := by
  apply LipschitzWith.of_dist_le_mul
  intro F G
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  apply passHeight_stable (onPlane_cont F) (onPlane_cont G) hp hq
  intro z hz
  rw [onPlane_apply F z hz, onPlane_apply G z hz, ← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist _

/-- The fixed-law family conclusion, with connectedness in the sup metric on C(D,ℝ).
Preconnectedness also covers the empty family. -/
theorem fixed_family (μ : Measure ℝ) [IsFiniteMeasure μ] (P Q : ℂ)
    (S : Set C(disc, ℝ)) (hS : IsPreconnected S)
    (hadm : ∀ F ∈ S, law (onPlane F) = μ ∧
      InteriorPass (onPlane F) P Q (passMap P Q F) ∧
      ∃ ω, Modulus ω ∧ osgood ω = ⊤ ∧ Regular ω (onPlane F)) :
    (passMap P Q '' S).Subsingleton := by
  have hs : passMap P Q '' S ⊆ possible μ := by
    rintro _ ⟨F,hF,rfl⟩
    obtain ⟨he,hp,ω,hw,hd,hf⟩ := hadm F hF
    exact ⟨onPlane F,ω,P,Q,he,hw,hd,hf,hp⟩
  have hle (F G : C(disc, ℝ)) (hF : F ∈ S) (hG : G ∈ S) :
      passMap P Q G ≤ passMap P Q F := by
    have hi := (hadm F hF).2.1
    have hcont := (passMap_lipschitz (inside_subset hi.left)
      (inside_subset hi.right)).continuous
    have hI := (hS.intermediate_value hF hG hcont.continuousOn).trans hs
    have hzero := measure_mono_null hI (fixed_law_null μ)
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hzero
    exact sub_nonpos.mp hzero
  rintro _ ⟨F,hF,rfl⟩ _ ⟨G,hG,rfl⟩
  exact le_antisymm (hle G F hG hF) (hle F G hF hG)

end MountainPasses
