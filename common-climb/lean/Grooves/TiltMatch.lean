import Grooves.TrackSpeed
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Tilt
open Route
variable (A : Tilt) (B : Pulse) {n i : ℕ} {x y t a b d e : ℝ} {p q u v : Plane} {N : Ruler}

theorem matched (hh : A.mapH B ≠ turn (A.mapH B)) : Matched (A.mapH B) (turn (A.mapH B)) := by
  have h := A.admissible B
  obtain ⟨d,hd⟩ := A.known B euclidean
  have hf := actual_pass h (A.mid_le B) hd
  have hg : bestPass (turn (A.mapH B)) = 400 := by
    refine actual_pass (turn_ok h) ?_ (fits_turn h hd)
    intro y
    change A.mapH B (-0,-y) ≤ _
    rw [neg_zero]
    exact A.mid_le B _
  refine ⟨hh,h,turn_ok h,hf,hg,(turn_law h).symm,
    fun x _ => (A.survey B x).2,fun x _ => (A.survey B x).1,
    fun x _ => congrArg sSup (A.survey B x).1,record h,A.feasible B,?_⟩
  intro N b
  simp only [← record h,A.feasible]

theorem separated (hn : 0 < n) (ha : a ∈ Icc (0:ℝ) 6)
    (h : 1/100 < 2*(n:ℝ)*a) :
    A.mapH (train n ha) ≠ turn (A.mapH (train n ha)) := by
  intro he
  obtain ⟨d,T,hT⟩ := A.known (train n ha) euclidean
  have hh : Landscape.Shared euclidean {A.mapH (train n ha),turn (A.mapH (train n ha))} 400 d := by
    rw [← he,Set.pair_eq_singleton]
    refine ⟨T,?_⟩
    intro f hf
    rw [mem_singleton_iff.mp hf]
    exact hT
  linarith [A.forced hn ha hh]

theorem enough (δ M : ℝ) (hd : 0 < δ) (hM : 0 ≤ M) :
    ∃ B, Matched (A.mapH B) (turn (A.mapH B)) ∧
      (∀ p, |A.mapH B p-turn (A.mapH B) p| ≤ δ) ∧
      (∀ p, back p-A.mapH B p ∈ Icc 0 δ ∧ back p-turn (A.mapH B) p ∈ Icc 0 δ) ∧
      ∀ N, 400+M < price N (A.mapH B) (turn (A.mapH B)) := by
  let a := min 6 (δ/2)
  have hp : 0 < a := lt_min (by norm_num) (by linarith)
  have ha : a ∈ Icc (0:ℝ) 6 := ⟨hp.le,min_le_left _ _⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((M+1)/(2*a))
  have hi := (div_lt_iff₀ (by linarith : 0 < 2*a)).mp hn
  have h0 : 0 < n := by
    by_contra! hn'
    rw [show n = 0 by omega,Nat.cast_zero,zero_mul] at hi
    linarith
  have hm := A.matched _ (A.separated h0 ha (by linarith))
  have hu : 2*a ≤ δ := by linarith [show a ≤ δ/2 from min_le_right _ _]
  refine ⟨_,hm,fun p => (A.difference n ha p).trans hu,?_,?_⟩
  · intro p
    exact ⟨Icc_subset_Icc_right hu (A.plane_close n ha p),
      Icc_subset_Icc_right hu (A.turned_close n ha p)⟩
  intro N
  refine lt_of_lt_of_le (show 400+M < 400+2*n*a-1/100 by linarith) (cost_at_least hm ?_)
  intro b d hh
  exact A.forced h0 ha ((shared_iff (pair_ok hm)).mpr hh)

end Tilt

end Sharp
end Grooves
