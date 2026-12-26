import Water.Pace

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.FixedFloor
open Paired Paired.Sard

open Last
open Down

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open scoped NNReal
/-! The cost of reaching a summit may be irregular on a closed
superlevel set. Along one finite route inside it the cost is continuous. -/

structure Bridge (K : Set ℂ) (g : ℂ → ℝ) (P Q : ℂ) where
  path : ℝ → ℂ
  first : path (-1) = P
  last : path 1 = Q
  stays : MapsTo path times K
  speed : ℝ≥0
  rate : ℝ≥0
  bound : LipschitzOnWith speed path times
  change : LipschitzOnWith rate (g ∘ path) times

variable {s : ℝ}
variable {K : Set ℂ} {g : ℂ → ℝ} {P Q U V : ℂ}

theorem prepend (T : Trail K g U V d) (h : (costs K g V P).Nonempty) :
    toPeak K g P U ≤ d + toPeak K g P V := by
  rw [add_comm,← sub_le_iff_le_add]
  apply le_csInf h
  rintro e ⟨W⟩
  linarith only [toPeak_le (T.join W)]

namespace Bridge
variable (D : Bridge K g P Q)

def along (x y t : ℝ) := x+t*(y-x)
theorem within_span (ht : t ∈ unit) : along x y t ∈ uIcc x y :=
  (convex_Icc _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc ht

theorem span_size (x y : ℝ) (hst : s ≤ t) :
    dist (along x y s) (along x y t) = dist x y * (t-s) := by
  rw [Real.dist_eq,Real.dist_eq,show along x y s - along x y t = (x-y)*(t-s) by
    unfold along;ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hst)]

theorem piece (hx : x ∈ times) (hy : y ∈ times) {L : ℝ≥0}
    (hl : LipschitzOnWith L (g ∘ D.path) (uIcc x y)) :
    Nonempty (Trail K g (D.path x) (D.path y) (L * dist x y)) := by
  have hi : MapsTo (along x y) unit times := fun _ h =>
    (convex_Icc _ _).add_smul_sub_mem hx hy h
  refine ⟨⟨D.path ∘ along x y,fun t => L * dist x y * t,D.speed * dist x y,
    by positivity,by simp [along],by simp [along],fun _ h => D.stays (hi h),
    by simp,by simp,?_⟩⟩
  intro s hs t ht h
  have hh := D.bound.dist_le_mul _ (hi hs) _ (hi ht)
  have hu := hl.dist_le_mul _ (within_span hs) _ (within_span ht)
  rw [span_size x y h,← mul_assoc] at hh hu
  rw [Real.dist_eq] at hu
  rw [← mul_sub]
  exact ⟨hh,mul_le_mul_of_nonneg_left h (by positivity),(le_abs_self _).trans hu⟩

theorem pay (hx : x ∈ times) (hy : y ∈ times) :
    Nonempty (Trail K g (D.path x) (D.path y) (D.rate * dist x y)) := by
  exact D.piece hx hy (D.change.mono (uIcc_subset_Icc hx hy))

theorem flat (hx : x ∈ times) (hy : y ∈ times)
    (h : ∀ t ∈ uIcc x y, g (D.path t) = a) :
    Nonempty (Trail K g (D.path x) (D.path y) 0) := by
  have hl : LipschitzOnWith 0 (g ∘ D.path) (uIcc x y) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simp [h _ hs,h _ ht]
  simpa only [NNReal.coe_zero,zero_mul] using D.piece hx hy hl

theorem reaches (hx : x ∈ times) (h : U = P ∨ U = Q) : (costs K g (D.path x) U).Nonempty := by
  rcases h with rfl|rfl
  · exact ⟨_,by simpa only [D.first] using D.pay hx first_time⟩
  exact ⟨_,by simpa only [D.last] using D.pay hx last_time⟩

theorem close (hx : x ∈ times) (hy : y ∈ times) (h : U = P ∨ U = Q) :
    toPeak K g U (D.path x) ≤ D.rate * dist x y + toPeak K g U (D.path y) :=
  prepend (D.pay hx hy).some (D.reaches hy h)

theorem cont (h : U = P ∨ U = Q) :
    ContinuousOn (toPeak K g U ∘ D.path) times := by
  refine (LipschitzOnWith.of_dist_le_mul (K := D.rate) ?_).continuousOn
  intro x hx y hy
  simp only [Function.comp_apply,Real.dist_eq,abs_le]
  have hf := D.close hx hy h
  have hb := D.close hy hx h
  rw [dist_comm] at hb
  rw [Real.dist_eq] at hb hf
  constructor <;> linarith

end Bridge
end Water.FixedFloor
