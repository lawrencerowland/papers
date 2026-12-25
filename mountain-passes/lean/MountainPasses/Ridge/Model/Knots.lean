import MountainPasses.Ridge.Model.Sweep

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {p : Fin n → ℝ}

/-- The open set of merger heights in a specified strict order. -/
def chamber (b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {p | (∀ j, p j ∈ Ioo (0:ℝ) 1) ∧ ∀ i j, b i < b j → p i < p j}

theorem chamber_open (b : Fin n → ℝ) : IsOpen (chamber b) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have h : ∀ᶠ q in 𝓝 p, ∀ j, q j ∈ Ioo (0:ℝ) 1 :=
    eventually_all.mpr fun j => (continuous_apply j).continuousAt (isOpen_Ioo.mem_nhds (hp.1 j))
  apply h.and
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : b i < b j
  · exact (show ∀ᶠ q in 𝓝 p, q i < q j from
      (isOpen_lt (continuous_apply i) (continuous_apply j)).mem_nhds (hp.2 i j hij)).mono fun _ h' _ => h'
  exact Eventually.of_forall fun _ h' => (hij h').elim

namespace Knot

abbrev Endpt (n : ℕ) := Option (Fin n)

def upper (p : Fin n → ℝ) : Endpt n → ℝ
  | none => 1
  | some i => p i

def lower (p : Fin n → ℝ) : Endpt n → ℝ
  | none => 0
  | some i => p i

theorem upper_sm (v : Endpt n) : ContDiff ℝ ∞ (fun p => upper p v) := by
  cases v
  · exact contDiff_const
  exact contDiff_apply ℝ ℝ _

theorem lower_sm (v : Endpt n) : ContDiff ℝ ∞ (fun p => lower p v) := by
  cases v
  · exact contDiff_const
  exact contDiff_apply ℝ ℝ _

structure Frame (b : Fin n → ℝ) : Prop where
  bounds : Low b
  distinct : Function.Injective b

variable {v u : Endpt n}

theorem upper_bounds (hb : Frame b) (v : Endpt n) : upper b v ∈ Ioc (1/3:ℝ) 1 := by
  cases v with
  | none => norm_num [upper]
  | some i => exact ⟨(hb.bounds i).1,(hb.bounds i).2.le.trans (by norm_num)⟩

theorem upper_inj (hb : Frame b) : Function.Injective (upper b) := by
  rintro (_|i) (_|j) h <;> simp only [upper] at h
  · rfl
  · linarith [(hb.bounds j).2]
  · linarith [(hb.bounds i).2]
  exact congrArg some (hb.distinct h)

def prev (b : Fin n → ℝ) (v : Endpt n) : Endpt n :=
  let s := Finset.univ.filter fun u => lower b u < upper b v
  if h : s.Nonempty then (s.exists_max_image (lower b) h).choose else none

theorem chosen (hb : Frame b) (v : Endpt n) :
    lower b (prev b v) < upper b v ∧
    ∀ u, lower b u < upper b v → lower b u ≤ lower b (prev b v) := by
  let s := Finset.univ.filter fun u => lower b u < upper b v
  have h : s.Nonempty := ⟨none,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    change (0:ℝ) < upper b v;linarith [(upper_bounds hb v).1]⟩⟩
  have hh := (s.exists_max_image (lower b) h).choose_spec
  unfold prev
  dsimp only
  rw [dif_pos h]
  exact ⟨(Finset.mem_filter.mp hh.1).2,fun u hu =>
    hh.2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)⟩

theorem prev_le (hb : Frame b) (h : upper b u < upper b v) :
    upper b u ≤ lower b (prev b v) := by
  cases u with
  | none => exact False.elim ((upper_bounds hb v).2.not_gt h)
  | some i => exact (chosen hb v).2 (some i) h

theorem spans (hp : p ∈ chamber b) (h : lower b u < upper b v) :
    upper p v - lower p u ∈ Ioc (0:ℝ) 1 := by
  cases u <;> cases v <;> simp only [upper,lower] at *
  · norm_num
  · rename_i i; exact ⟨by linarith [(hp.1 i).1],by linarith [(hp.1 i).2]⟩
  · rename_i i; exact ⟨by linarith [(hp.1 i).2],by linarith [(hp.1 i).1]⟩
  rename_i i j
  exact ⟨sub_pos.mpr (hp.2 i j h),by linarith [(hp.1 i).1,(hp.1 j).2]⟩

theorem self (hb : Frame b) : b ∈ chamber b :=
  ⟨fun j => ⟨by linarith [(hb.bounds j).1],by linarith [(hb.bounds j).2]⟩,fun _ _ h => h⟩

def step (b p : Fin n → ℝ) (v : Endpt n) := upper p v - lower p (prev b v)

def slope (b p : Fin n → ℝ) := (∏ v : Endpt n, step b p v)/2

theorem step_bound (hb : Frame b) (hp : p ∈ chamber b) (v : Endpt n) :
    step b p v ∈ Ioc (0:ℝ) 1 := spans hp (chosen hb v).1

theorem slope_pos (hb : Frame b) (hp : p ∈ chamber b) : 0 < slope b p :=
  half_pos (Finset.prod_pos fun v _ => (step_bound hb hp v).1)

theorem slope_lt (hb : Frame b) (hp : p ∈ chamber b) (v : Endpt n) :
    slope b p < step b p v := by
  have h := step_bound hb hp
  unfold slope
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (h v).1.le (Finset.prod_le_one (fun i _ => (h i).1.le)
      (fun i _ => (h i).2))) (by norm_num)) (half_lt_self (h v).1)

theorem slope_small (hb : Frame b) (hp : p ∈ chamber b) : slope b p < 1 :=
  (slope_lt hb hp none).trans_le (step_bound hb hp none).2

theorem step_sm (b : Fin n → ℝ) (v : Endpt n) : ContDiff ℝ ∞ (fun p => step b p v) :=
  (upper_sm v).sub (lower_sm _)

theorem slope_sm (b : Fin n → ℝ) : ContDiff ℝ ∞ (slope b) := by
  suffices ∀ s : Finset (Endpt n), ContDiff ℝ ∞ (fun p => ∏ v ∈ s, step b p v) from
    (this Finset.univ).div_const _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (𝕜 := ℝ) (n := ∞) (c := (1:ℝ)) (E := Fin n → ℝ))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (step_sm b i).mul ih

end Knot
end MountainPasses.Ridge
