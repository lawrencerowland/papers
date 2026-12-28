import Grooves.Exits
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

theorem realised {L δ : ℝ} (hδ : 0 < δ) : Realised L δ :=
  realise_from_dome (fun s => (Summit.exists_summit s).map Summit.disc) hδ

/-- An exact least upper bound at every possible slope cap. -/
theorem exact_cap (N : Ruler) (L δ : ℝ) (hL : 800 < L) (hδ : 0 < δ) :
    IsLUB (prices N L δ) L :=
  sharp hL (realised hδ) N

/-- The same two terrains approach the cap for every allowed ruler. -/
theorem simultaneous (L δ ε : ℝ) (hL : 800 < L) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ f g : Plane → ℝ, Matched f g ∧ SlopeCap f L ∧ SlopeCap g L ∧
      (∀ p, |f p-g p| ≤ δ) ∧ ∀ N, L-ε < price N f g ∧ price N f g < L := by
  let η := min (ε/12) (min (1/200) ((L-800)/16))
  have hp : 0 < η := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have hu : η < 1/100 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  obtain ⟨f,hm,hf,hg,hd,C,⟨J⟩⟩ := realised (L:=L) hδ η hp hu (by
    linarith [show η ≤ (L-800)/16 from (min_le_right _ _).trans (min_le_right _ _)])
  refine ⟨f,turn f,hm,hf,hg,hd,fun N => ⟨?_,strict_bound hm hf hg N⟩⟩
  linarith [lower hp hm C J N,show η ≤ ε/12 from min_le_left _ _]

theorem centimetre :
    ∃ f g : Plane → ℝ, Matched f g ∧ (∀ p, |f p-g p| ≤ 0.01) ∧
      ∀ N, 1400.01 ≤ price N f g := by
  have h : (0.005:ℝ) ∈ Icc (0:ℝ) 6 := by norm_num
  have hn : 0 < (100002:ℕ) := by decide
  have hm := matched _ (separated hn h (by norm_num))
  refine ⟨_,_,hm,fun p => (difference 100002 h p).trans (by norm_num),?_⟩
  intro N
  apply cost_at_least hm
  intro b d hh
  have he := forced hn h ((shared_iff (pair_ok hm)).mpr hh)
  norm_num at he ⊢
  linarith

end Sharp
end Grooves
