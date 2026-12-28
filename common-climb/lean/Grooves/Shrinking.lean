import Grooves.PlainRecord
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

open Route
variable {n : ℕ} {N : Ruler} {f g : Plane → ℝ} {d b ε : ℝ}

def gap (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem gap_pos (n : ℕ) : 0 < gap n := by unfold gap;positivity

theorem gap_small (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, gap n < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop k] with n hn
  have h : (k:ℝ) ≤ n := by exact_mod_cast hn
  apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  linarith [(div_lt_iff₀ he).mp hk,mul_le_mul_of_nonneg_right h he.le]

structure Stage (n : ℕ) (f g : Plane → ℝ) : Prop where
  matched : Matched f g
  tube : ∀ p, Tilt.back p-f p ∈ Icc 0 (gap n) ∧ Tilt.back p-g p ∈ Icc 0 (gap n)
  large : ∀ R : Ruler, 400+(n:ℝ) < price R f g
  near : ∀ R : Ruler, fitsR R f (R.step P Q+gap n) 400
  exactOn : ∀ (R : Ruler) (e : ℝ), gap n/2 ≤ e → R.norm (1+e) (1-e) = R.diag →
    ∀ d b, fitsR R f d b ↔ R.step P Q ≤ d ∧ 400 ≤ b

theorem stages (n : ℕ) : ∃ f g, Stage n f g := by
  obtain ⟨A,hA⟩ := Tilt.choose (half_pos (gap_pos n))
  obtain ⟨B,hm,_,ht,hp⟩ := A.enough (gap n) n (gap_pos n) (Nat.cast_nonneg _)
  exact ⟨_,_,hm,ht,hp,fun R => A.close_distance B R (by linarith),
    fun _ _ h => A.full_record B (hA.trans h)⟩

theorem answer_floor (h : Stage n f g) (hf : fitsR N f d b) : 400 ≤ b :=
  (h.matched.2.2.2.2.2.2.2.2.2.2.1 N b).mp ⟨d,hf⟩

theorem flat_tail {f g : ℕ → Plane → ℝ} (hs : ∀ n, Stage n (f n) (g n))
    (hn : Flat N) :
    ∀ᶠ n in atTop, ∀ d b, fitsR N (f n) d b ↔ N.step P Q ≤ d ∧ 400 ≤ b := by
  obtain ⟨e,he,hf⟩ := hn
  filter_upwards [gap_small he.1] with n h
  exact (hs n).exactOn N e (by linarith [he.1]) hf

theorem grid_record (h : Stage n f g) :
    ∀ d b, fitsR coordinate f d b ↔ coordinate.step P Q ≤ d ∧ 400 ≤ b := by
  apply h.exactOn coordinate 1
  · have ht : gap n ≤ 1 := by
      unfold gap
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith
  norm_num [coordinate,Ruler.diag]

end Sharp
end Grooves
