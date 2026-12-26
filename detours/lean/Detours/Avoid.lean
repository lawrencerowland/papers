import Detours.Repair

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {K C : Set Plane} {p q o : Plane} {s d u r : ℝ} {f : Plane → ℝ}

def allow (f : Plane → ℝ) (s : ℝ) (C : Set Plane) := Water.Detour.dry f s \ C

theorem high (hf : Admissible f) (hx : s ≤ f p)
    (T : Trip (sphere o r) p q d)
    (hh : ∀ x ∈ sphere o r, f x ≠ s) (t : ℝ) : s < f (T.go t) := by
  by_contra! h
  have hh' : s ≤ f (T.go 0) := T.start.symm ▸ hx
  obtain ⟨x,hx'⟩ := intermediate_value_univ t 0
    (hf.smooth.continuous.comp T.lipschitz.continuous)
    (show s ∈ Icc (f (T.go t)) (f (T.go 0)) from ⟨h,hh'⟩)
  exact hh _ (T.inside x) hx'

theorem bypass_one (hf : Admissible f) (hs : 0 < s) (ht : s < 800)
    (hh : s ∉ MountainPasses.exceptional (law f))
    (T : Trip (allow f s C) P Q d) (hc : C ⊆ critical f s)
    (ho : o ∈ critical f s) (hu : 0 < u) :
    Nonempty (Trip (allow f s (insert o C)) P Q (d+u)) := by
  have hp : 0 < dist P o := dist_pos.mpr (fun h => by
    have h' : f P = 800 := hf.left
    rw [h,ho.2.1] at h'
    exact ht.ne h')
  have hq : 0 < dist Q o := dist_pos.mpr (fun h => by
    have h' : f Q = 800 := hf.right
    rw [h,ho.2.1] at h'
    exact ht.ne h')
  obtain ⟨r,⟨hr,hr'⟩,hF,hB⟩ := clear hf hs ho hh
    (lt_min hp (lt_min hq (show 0 < u/8 by positivity)))
  rw [lt_min_iff,lt_min_iff] at hr'
  have he : allow f s (insert o C) = allow f s C \ {o} := by
    ext x
    simp only [allow,Set.mem_diff,mem_insert_iff,mem_singleton_iff]
    tauto
  rw [he]
  apply bypass T hr hr'.1 hr'.2.1 (by linarith [hr'.2.2])
  intro x hx y _ ha hb
  let J := (perimeter hr ha hb).some
  refine ⟨⟨J.go,J.nonneg,J.start,J.stop,?_,J.speed⟩⟩
  intro z
  have h' := high hf hx.1.2 J hB z
  refine ⟨⟨⟨hF (J.inside _),h'.le⟩,fun h => h'.ne' (hc h).2.1⟩,?_⟩
  intro h
  have he : J.go z = o := h
  exact h'.ne' ((congrArg f he).trans ho.2.1)

theorem remove_finite (hf : Admissible f) (hs : 0 < s) (ht : s < 800)
    (hh : s ∉ MountainPasses.exceptional (law f))
    (T : crosses f s d) (hfin : C.Finite) (hc : C ⊆ critical f s)
    (hu : 0 < u) : Nonempty (Trip (allow f s C) P Q (d+u)) := by
  induction C,hfin using Set.Finite.induction_on generalizing u with
  | empty =>
    rw [allow,Set.diff_empty]
    exact Water.Detour.slow T.some (by linarith)
  | @insert o C _ _ ih =>
    have hsub : C ⊆ critical f s := (subset_insert _ _).trans hc
    have h' := ih hsub (half_pos hu)
    rw [show d+u = d+u/2+u/2 by ring]
    exact bypass_one hf hs ht hh h'.some hsub (hc (mem_insert _ _)) (half_pos hu)

end Jump
end Detours
