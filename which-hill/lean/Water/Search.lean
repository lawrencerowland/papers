import Water.Reading

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Compass
open Paired Paired.Sard

open Last SixCases LocalView Movie

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! Compare panels of decreasing scale with their known readings on
the initial hill. At the first difference one can stop that panel,
choose a new one from the address alone and read off the answers. -/

def scale (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale;positivity

def batch (n : ℕ) := (twenty (scale_pos n)).choose

theorem batch_spec (n : ℕ) : panel (batch n) (scale n) :=
  (twenty (scale_pos n)).choose_spec

theorem detects (t : ℝ) :
    film t ≠ reference ↔ ∃ n : ℕ, ∃ p ∈ batch n, film t p ≠ reference p := by
  refine ⟨fun h => ?_,fun ⟨_,p,_,hp⟩ he => hp (congrFun he p)⟩
  have ht : 0 < t := lt_of_not_ge fun he => h (opening he)
  obtain ⟨n,hn⟩ := exists_nat_gt t⁻¹
  have he : scale n < t := (inv_lt_comm₀ (by positivity) ht).mpr (by linarith)
  by_contra! hh
  apply h
  apply stationary
  have hf : readings (batch n) (film t) = readings (batch n) (landscape 99) :=
    funext fun p => hh _ _ p.property
  rw [← ready (batch_spec n) (scale_pos n) he.le,hf,decode (batch_spec n) (by norm_num)]

theorem reference_iff (t : ℝ) : film t = reference ↔ index t = 99 := by
  refine ⟨fun h => ?_,stationary⟩
  rcases le_or_gt t 0 with ht|ht
  · rw [index,if_neg ht.not_gt]
  obtain ⟨A,ha⟩ := twenty ht
  rw [← ready ha ht le_rfl,h]
  exact decode ha (by norm_num : (99:ℝ) ∈ Icc (97:ℝ) 100)

def after (p : Plane) : Finset Plane :=
  if h : 0 < p.1 then (twenty (half_pos h)).choose else ∅

theorem after_spec (p : Plane) (h : 0 < p.1) : panel (after p) (p.1/2) := by
  rw [after,dif_pos h]
  exact (twenty (half_pos h)).choose_spec

theorem needs (p : Plane) : (after p).card ≤ 20 ∧ ∀ q ∈ after p, q ∈ frame := by
  by_cases hp : 0 < p.1
  · have he := after_spec p hp
    exact ⟨he.1,fun _ h => (he.2.1 _ h).1⟩
  simp [after,hp]

theorem settles {p : Plane} (h : film t p ≠ reference p) :
    lookup (after p) (readings (after p) (film t)) = index t := by
  obtain ⟨hp,ht⟩ := changed h
  exact ready (after_spec p hp) (half_pos hp) ht.le

theorem once_found :
    (∀ n, (batch n).card ≤ 20 ∧ ∀ p ∈ batch n, p ∈ frame) ∧
    (∀ t, film t ≠ reference ↔ ∃ n : ℕ, ∃ p ∈ batch n, film t p ≠ reference p) ∧
    (∀ p, (after p).card ≤ 20 ∧ ∀ q ∈ after p, q ∈ frame) ∧
    ∀ t p, film t p ≠ reference p → ∀ C F D J : Prop, answers (film t) C F D J ↔
      answers (landscape (lookup (after p) (readings (after p) (film t)))) C F D J := by
  refine ⟨fun n => ⟨(batch_spec n).1,fun p hp => ((batch_spec n).2.1 p hp).1⟩,
    detects,needs,fun t p h C F D J => ?_⟩
  rw [settles h,classification]

end Water.Compass
