import Grooves.Mask

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Linear

theorem choose_count {L K a : ℝ} (hL : K+4*π < L) (ha : 0 < a) (hu : a ≤ 1/100) :
    ∃ n : ℕ, 0 < n ∧ K + 200*π*n*a ≤ L ∧
      (L-(K+4*π))/(100*π) < 2*n*a-1/100 := by
  have hp := Real.pi_pos
  let x := (L-K-2*π)/(200*π*a)
  have h : 0 < x := div_pos (by linarith) (by positivity)
  let n := ⌈x⌉₊
  have h₁ : L-K-2*π ≤ (n:ℝ)*(200*π*a) :=
    (div_le_iff₀ (by positivity : 0 < 200*π*a)).mp (Nat.le_ceil x)
  have h₂ : ((n:ℝ)-1)*(200*π*a) < L-K-2*π := by
    rw [← lt_div_iff₀ (by positivity : 0 < 200*π*a)]
    exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one h.le)
  refine ⟨n,Nat.ceil_pos.mpr h,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hu hp.le]
  rw [div_lt_iff₀ (by positivity : 0 < 100*π)]
  linarith

/-- The same additive constant works for every resolution, including resolutions
    far below one centimetre. This proof uses the original, fixed openings. -/
theorem growth :
    ∃ C : ℝ, 0 < C ∧ ∀ δ > (0:ℝ), ∀ L > C, ∃ f g : Plane → ℝ,
      Matched f g ∧ SlopeCap f L ∧ SlopeCap g L ∧ (∀ p, |f p-g p| ≤ δ) ∧
      ∀ N, 400+(L-C)/(100*π) < price N f g ∧ price N f g < L := by
  obtain ⟨K,hK,h⟩ := uniform_caps
  refine ⟨K+4*π,by positivity,?_⟩
  intro δ hd L hL
  let a := min (1/100) (δ/2)
  have ha : 0 < a := lt_min (by norm_num) (by linarith)
  have hu : a ≤ 1/100 := min_le_left _ _
  have he : a ∈ Icc (0:ℝ) 6 := ⟨ha.le,by linarith⟩
  obtain ⟨n,hn,hb,hg⟩ := choose_count hL ha hu
  have hpos : 0 < (L-(K+4*π))/(100*π) := div_pos (by linarith) (by positivity)
  have hm := matched _ (separated hn he (by linarith))
  have hf := bigger_cap (h n a he) hb
  refine ⟨_,_,hm,hf,turn_cap hf,fun p => (difference n he p).trans
    (by linarith [show a ≤ δ/2 from min_le_right _ _]),?_⟩
  intro N
  refine ⟨?_,strict_bound hm hf (turn_cap hf) N⟩
  have hh := cost_at_least (N:=N) hm (fun _ _ w => forced hn he ((shared_iff (pair_ok hm)).mpr w))
  linarith

end Linear
end Grooves
