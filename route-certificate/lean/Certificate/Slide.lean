import Certificate.Readings

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate.Sample

variable {ε δ x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


local notation "S" => Real.smoothTransition

/-- Move the start of the north slope before adding the small height
change. Each parameter separately gives a smooth family at zero. -/
def shiftOnly (n : ℕ) (a δ : ℝ) (p : Plane) :=
  let q := (wind n).map p
  edge q.1 * (column 0 q.1 q.2 +
    (top 1 q.1 - sill 0 q.1)*(S (q.2-δ)-S q.2)*weight a q.2)

theorem on_zero (n : ℕ) (a δ : ℝ) : mapHill n a δ 0 = shiftOnly n a δ := by
  ext p
  simp only [mapHill,Function.comp_apply,hill,altered,zero_mul,add_zero,shiftOnly]

theorem unchanged (n : ℕ) (a : ℝ) : shiftOnly n a 0 = terrain n 0 := by
  ext p
  simp only [terrain,Function.comp_apply,base,shiftOnly,sub_zero,sub_self,
    mul_zero,zero_mul,add_zero]

theorem joint_shift (n : ℕ) (a : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => shiftOnly n a p.1 p.2) := by
  have h := (wind n).smooth
  have hs : ContDiff ℝ ∞ S := smoothTransition.contDiff
  unfold shiftOnly
  dsimp only
  unfold weight column sill
  fun_prop

theorem joint_lift (n : ℕ) (a δ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => mapHill n a δ p.1 p.2) := by
  have h := (wind n).smooth
  have hs : ContDiff ℝ ∞ S := smoothTransition.contDiff
  simp only [mapHill,Function.comp_apply,hill,altered,weight,sign,column,sill]
  fun_prop

theorem drift_of_jets {f g : Plane → ℝ} (hf : Admissible f) (hg : Admissible g)
    (ht : 0 < t)
    (h : ∀ p ∈ frame, dist (iteratedFDeriv ℝ 1 g p) (iteratedFDeriv ℝ 1 f p) < t)
    (N : Ruler) : Drift N f g t := by
  have hs := hg.smooth.sub hf.smooth
  have key (p) (hp : p ∈ frame) : ‖fderiv ℝ (g-f) p‖ ≤ t := by
    have hv := h _ hp
    have h₁ : ContDiffAt ℝ 1 g p := (hg.smooth.of_le (by simp)).contDiffAt
    have h₂ : ContDiffAt ℝ 1 (-f) p := (hf.smooth.neg.of_le (by simp)).contDiffAt
    rw [dist_eq_norm,sub_eq_add_neg,← iteratedFDeriv_neg_apply,
      ← iteratedFDeriv_add_apply (i:=1) h₁ h₂,← sub_eq_add_neg] at hv
    have hu : ‖iteratedFDeriv ℝ 0 (fderiv ℝ (g-f)) p‖ = ‖iteratedFDeriv ℝ 1 (g-f) p‖ :=
      norm_iteratedFDeriv_fderiv
    rw [norm_iteratedFDeriv_zero] at hu
    exact hu.le.trans hv.le
  refine ⟨ht.le,?_⟩
  intro p hp q hq
  apply le_trans _ (mul_le_mul_of_nonneg_left (step_dist N p q) ht.le)
  rw [← Real.norm_eq_abs,dist_eq_norm]
  exact frame_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hs.differentiable (by simp) z) key hq hp

end Route.Gate.Sample
