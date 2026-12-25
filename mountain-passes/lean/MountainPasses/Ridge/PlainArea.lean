import MountainPasses.Ridge.Cut

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {p : Fin n → ℝ}

variable {w : ℝ → ℝ} {t : ℝ} {m : Plan w b}
variable {u : Fin (n+1) → ℝ → ℝ}
open Knot

variable {A : Set ℂ} {B : Finset (Fin (n+1))}

variable {s : Mark n → ℂ}

open Classical in
def leaves (s : Mark n → ℂ) (C : Set ℂ) :=
  Finset.univ.filter fun i => s (.inl i) ∈ C

theorem mem_leaves : i ∈ leaves s A ↔ s (.inl i) ∈ A := by simp [leaves]

/-- The measure on the right of equation (1). Only the values of u on
the closed height interval are relevant. -/
def branchLaw (u : Fin (n+1) → ℝ → ℝ) (t : ℝ) (B : Finset (Fin (n+1))) : Measure ℝ :=
  (volume.restrict (Icc t 1)).withDensity (fun y => ENNReal.ofReal (∑ i ∈ B, u i y))

theorem totalLaw (hu : Shares u) :
    branchLaw u 0 Finset.univ = volume.restrict (Icc (0:ℝ) 1) := by
  unfold branchLaw
  refine Eq.trans (withDensity_congr_ae (g := 1) ?_) withDensity_one
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simp only [hu.sum x hx,ENNReal.ofReal_one,Pi.one_apply]

theorem branch_eq {f : ℂ → ℝ} (hf : Measurable f) (ha : A ⊆ disc)
    (h : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ z in A, g (f z)) =
        ENNReal.ofReal π * ∫⁻ y in Icc t 1, ENNReal.ofReal (∑ i ∈ B, u i y) * g y) :
    (area.restrict A).map f = branchLaw u t B := by
  ext E hE
  rw [Measure.map_apply hf hE,area,Measure.restrict_smul,Measure.restrict_restrict_of_subset ha,
    Measure.smul_apply,smul_eq_mul,← lintegral_indicator_one (hf hE)]
  have he : (f ⁻¹' E).indicator (1 : ℂ → ℝ≥0∞) = fun z => E.indicator 1 (f z) :=
    funext fun z => indicator_comp_right f (g := 1)
  rw [he,h _ (measurable_one.indicator hE),
    ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top,
    branchLaw,withDensity_apply _ hE,← lintegral_indicator hE]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ E <;> simp [hy]

namespace Assembly
variable (d : Assembly w b s u)

theorem ordinary_mass (hp : p ∈ chamber b) (h : Block d.model x A B)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in d.motion.T p '' A, g (d.land p z)) =
      ENNReal.ofReal π * ∫⁻ t in Icc (liftH b p x) 1, ENNReal.ofReal (∑ i ∈ B, u i t) * g t := by
  let C := d.motion.T p '' A
  have hc : MeasurableSet C := ((d.motion.homeo hp).isClosedMap A h.closed).measurableSet
  let v := fun z => g (d.land p z)
  have hv : Measurable v := hg.comp (d.c1 hp).continuous.measurable
  have he := d.motion.moves p hp _ (hv.indicator hc)
  simp only [ordinary,ENNReal.ofReal_one,one_mul,lintegral_indicator hc] at he
  change (∫⁻ z in C, v z) = _
  rw [← he,← d.budget.weighted hp h g hg,← lintegral_indicator h.closed.measurableSet]
  apply lintegral_congr
  intro z
  have hi : d.motion.T p z ∈ C ↔ z ∈ A := (d.motion.homeo hp).injective.mem_set_image
  by_cases hz : z ∈ A
  · rw [indicator_of_mem (hi.mpr hz),indicator_of_mem hz]
    unfold v
    rw [d.transports hp]
  rw [indicator_of_notMem (mt hi.mp hz),indicator_of_notMem hz,mul_zero]

theorem branch (hp : p ∈ chamber b) (h : Block d.model x A B) :
    (area.restrict (d.motion.T p '' A)).map (d.land p) = branchLaw u (liftH b p x) B := by
  refine branch_eq (d.c1 hp).continuous.measurable ?_ (d.ordinary_mass hp h)
  rintro _ ⟨z,hz,rfl⟩
  exact (d.motion.preserves p hp _).mpr ((d.model.nonnegative _).mp (h.cut.1.trans (h.sub hz)))

theorem uniform (hp : p ∈ chamber b) : law (d.land p) = volume.restrict (Icc (0:ℝ) 1) := by
  have he : d.motion.T p '' disc = disc := by
    ext z
    obtain ⟨y,rfl⟩ := (d.motion.homeo hp).surjective z
    exact (d.motion.homeo hp).injective.mem_set_image.trans (d.motion.preserves p hp y).symm
  have ha : area.restrict disc = area := by
    rw [area,Measure.restrict_smul,Measure.restrict_restrict_of_subset (Subset.refl _)]
  have hh := d.branch hp (disc_block d.model)
  rwa [he,ha,Knot.zero d.budget.frame,totalLaw d.budget.shares] at hh

theorem equation_one (hp : p ∈ chamber b) (ht : t ∈ Icc (0:ℝ) 1)
    (hz : z ∈ MountainPasses.high (d.land p) t) :
    let C := connectedComponentIn (MountainPasses.high (d.land p) t) z
    (area.restrict C).map (d.land p) = branchLaw u t (leaves s C) := by
  obtain ⟨x,hx,rfl⟩ := covers d.budget.frame hp ht
  obtain ⟨y,rfl⟩ := (d.motion.homeo hp).surjective z
  have hy := (d.cuts hp hx.1 y).mp hz
  let D := connectedComponentIn (high d.model.F x) y
  have hm (i : Fin (n+1)) :
      i ∈ leaves s (d.motion.T p '' D) ↔ (Ridge.peak i:ℂ) ∈ D := by
    rw [mem_leaves,← d.forward hp]
    exact (d.motion.homeo hp).injective.mem_set_image
  have he := d.branch hp (component_block d.model hx hy hm)
  rw [d.branch_image hp hx.1 hy] at he
  exact he

end Assembly
end MountainPasses.Ridge
