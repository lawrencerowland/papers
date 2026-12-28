import Grooves.Dip
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

variable {p q : Plane} {r t L : ℝ}

def segmentAt (p q : Plane) (t : ℝ) : Plane :=
  ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2)

theorem segment_left (p q : Plane) (ht : 0 ≤ t) :
    euclidean.step p (segmentAt p q t) = t*euclidean.step p q := by
  unfold Ruler.step segmentAt
  simp only
  rw [show p.1-((1-t)*p.1+t*q.1) = t*(p.1-q.1) by ring,
      show p.2-((1-t)*p.2+t*q.2) = t*(p.2-q.2) by ring]
  exact euclidean.scale _ ht _ _

theorem split_rho (hp : rho p ≤ r) (hq : r ≤ rho q) :
    ∃ u, rho u = r ∧ euclidean.step p u+euclidean.step u q = euclidean.step p q := by
  have hc : Continuous (rho ∘ segmentAt p q) :=
    rho_cont.comp (by unfold segmentAt;fun_prop)
  have hm : r ∈ Icc ((rho ∘ segmentAt p q) 0) ((rho ∘ segmentAt p q) 1) := by
    simpa [segmentAt] using (show r ∈ Icc (rho p) (rho q) from ⟨hp,hq⟩)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hm
  refine ⟨segmentAt p q t,he,?_⟩
  have hf : segmentAt p q t = segmentAt q p (1-t) := by
    ext <;> simp [segmentAt] <;> ring
  rw [segment_left p q ht.1,euclidean.step_comm (segmentAt p q t) q,hf,
    segment_left q p (sub_nonneg.mpr ht.2),euclidean.step_comm q p]
  ring

theorem glue_radius {f : Plane → ℝ}
    (hi : ∀ p q, rho p ≤ r → rho q ≤ r → |f p-f q| ≤ L*euclidean.step p q)
    (ho : ∀ p q, r ≤ rho p → r ≤ rho q → |f p-f q| ≤ L*euclidean.step p q) (p q : Plane) :
    |f p-f q| ≤ L*euclidean.step p q := by
  have hmix (u v : Plane) (hu : rho u ≤ r) (hv : r ≤ rho v) :
      |f u-f v| ≤ L*euclidean.step u v := by
    obtain ⟨z,hz,he⟩ := split_rho hu hv
    have h := abs_sub_le (f u) (f z) (f v)
    rw [← he]
    linarith only [h,hi _ _ hu hz.le,ho _ _ hz.ge hv]
  rcases le_total (rho p) r with hp|hp <;> rcases le_total (rho q) r with hq|hq
  · exact hi _ _ hp hq
  · exact hmix _ _ hp hq
  · rw [abs_sub_comm,euclidean.step_comm];exact hmix _ _ hq hp
  exact ho _ _ hp hq

end Sharp
end Grooves
