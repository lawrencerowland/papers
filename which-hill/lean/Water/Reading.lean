import Water.Twenty

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Compass
open Paired Paired.Sard

open Last SixCases LocalView Movie

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! Knowing the dial is enough. Recovering time is neither required
nor claimed. The inverse acts on a tuple of exact reals. -/

def index (t : ℝ) := if 0 < t then Movie.setting t else 99

theorem index_range (t : ℝ) : index t ∈ Icc (97:ℝ) 100 := by
  unfold index
  split
  · unfold Movie.setting dial
    exact ⟨by linarith [neg_one_le_sin t⁻¹],by linarith [sin_le_one t⁻¹]⟩
  norm_num

theorem classification (t : ℝ) (C F D J : Prop) :
    answers (film t) C F D J ↔ answers (landscape (index t)) C F D J := by
  rcases le_or_gt t 0 with h|h
  · rw [opening h,index,if_neg h.not_gt];rfl
  rw [plays h,index,if_pos h,identical h]

theorem stationary (h : index t = 99) : film t = reference := by
  rcases le_or_gt t 0 with ht|ht
  · exact opening ht
  rw [index,if_pos ht] at h
  rw [plays ht,h,centre_value]

theorem changed {p : Plane} (h : film t p ≠ reference p) :
    0 < p.1 ∧ p.1/2 < t := by
  have ht : 0 < t := lt_of_not_ge fun he => h (congrFun (opening he) p)
  rw [plays ht] at h
  constructor
  · exact lt_of_not_ge fun he => h ((left_view _ _ he p.2).1)
  by_contra! he
  apply h
  rw [narrow,away ht (show 2*t ≤ p.1 by linarith)]
  rfl

theorem full {p : Plane} (hp : p.1 < t) (ht : 0 < t) :
    film t p = landscape (index t) p := by
  rw [plays ht,index,if_pos ht,narrow,inside ht hp.le]

def readings (A : Finset Plane) (f : Plane → ℝ) : A → ℝ := fun p => f p.val

def lookup (A : Finset Plane) (z : A → ℝ) : ℝ := by
  classical
  exact if h : ∃ u ∈ Icc (97:ℝ) 100, readings A (landscape u) = z then h.choose else 99

variable {A : Finset Plane}

theorem decode (h : panel A d) (hu : u ∈ Icc (97:ℝ) 100) :
    lookup A (readings A (landscape u)) = u := by
  unfold lookup
  split
  next he =>
    exact h.2.2 _ he.choose_spec.1 _ hu
      (fun p hp => congrFun he.choose_spec.2 (⟨p,hp⟩ : A))
  next he => exact (he ⟨u,hu,rfl⟩).elim

theorem ready (h : panel A d) (hd : 0 < d) (ht : d ≤ t) :
    lookup A (readings A (film t)) = index t := by
  have hh : readings A (film t) = readings A (landscape (index t)) :=
    funext fun p => full (((h.2.1 _ p.property).2.2).trans_le ht) (hd.trans_le ht)
  rw [hh,decode h (index_range t)]

end Water.Compass
