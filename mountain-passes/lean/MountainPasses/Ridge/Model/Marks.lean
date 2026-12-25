import MountainPasses.Ridge.Model.ControlCompact

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

/-- In-order numbering. There are n gaps, n+1 leaves, with sites distinct
even when the heights of the leaves agree. -/
abbrev Mark (n : ℕ) := Fin (n+1) ⊕ Fin n

def index {n : ℕ} : Mark n → ℕ
  | .inl i => 2*i.val
  | .inr j => 2*j.val+1

def dx (n : ℕ) : ℝ := 1 / (64*((n:ℝ)+1))
def loc (n k : ℕ) : ℝ := ((k:ℝ)-n)*dx n
def peak {n : ℕ} (i : Fin (n+1)) := loc n (2*i.val)
def gap {n : ℕ} (j : Fin n) := loc n (2*j.val+1)
def mark {n : ℕ} (v : Mark n) : ℂ := loc n (index v)
def ridge {n : ℕ} (i : Fin (n+1)) : Set ℝ :=
  {x | ∀ j : Fin n, (j.val < i.val → gap j < x) ∧ (i.val ≤ j.val → x < gap j)}
def lane {n : ℕ} (i : Fin (n+1)) : Set ℂ := Complex.re ⁻¹' ridge i

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}

theorem dx_pos (n : ℕ) : 0 < dx n := by unfold dx;positivity

theorem index_inj {n : ℕ} : Function.Injective (@index n) := by
  rintro (i|j) (k|l) h <;> simp only [index] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · omega
  · omega
  exact congrArg Sum.inr (Fin.ext (by omega))

theorem index_le (v : Mark n) : index v ≤ 2*n := by
  rcases v with i|j <;> simp only [index] <;> omega

theorem loc_step (n k : ℕ) : loc n (k+1) = loc n k + dx n := by
  unfold loc
  push_cast
  ring

theorem loc_strict (n : ℕ) : StrictMono (loc n) := by
  intro k l h
  exact mul_lt_mul_of_pos_right (sub_lt_sub_right (by exact_mod_cast h) _) (dx_pos n)

theorem loc_gap (h : k < l) : loc n k + dx n ≤ loc n l := by
  rw [← loc_step];exact (loc_strict n).monotone h

theorem loc_small (h : k ≤ 2*n) : |loc n k| < 1/64 := by
  have ht : (k:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast h
  have h0 : 0 ≤ (k:ℝ) := by positivity
  unfold loc dx
  rw [abs_lt]
  constructor <;> field_simp <;> linarith

theorem peak_small (i : Fin (n+1)) : |peak i| < 1/64 :=
  loc_small (index_le (Sum.inl i))

theorem gap_small (j : Fin n) : |gap j| < 1/64 :=
  loc_small (index_le (Sum.inr j))

theorem mark_inj {n : ℕ} : Function.Injective (@mark n) :=
  fun _ _ h => index_inj ((loc_strict _).injective (Complex.ofReal_injective h))

theorem mark_small (v : Mark n) : ‖mark v‖ < 1/64 := by
  rw [mark,Complex.norm_real,Real.norm_eq_abs]
  exact loc_small (index_le _)

theorem peak_left : peak i < gap j ↔ i.val ≤ j.val := by
  rw [peak,gap,(loc_strict n).lt_iff_lt]
  omega

theorem peak_right : gap j < peak i ↔ j.val < i.val := by
  rw [peak,gap,(loc_strict n).lt_iff_lt]
  omega

theorem gap_strict (n) : StrictMono (@gap n) :=
  fun _ _ h => loc_strict n (by change _ < _ at h; simp only [Fin.lt_def] at h; omega)

theorem ridge_open (i : Fin (n+1)) : IsOpen (ridge i) := by
  have he : ridge i = ⋂ j : Fin n, if j.val < i.val then Ioi (gap j) else Iio (gap j) := by
    ext x
    rw [mem_iInter]
    apply forall_congr'
    intro j
    split <;> simp only [mem_Ioi,mem_Iio] <;> grind
  rw [he]
  exact isOpen_iInter_of_finite (fun _ => by split <;> simp [isOpen_Ioi,isOpen_Iio])

theorem lane_open (i : Fin (n+1)) : IsOpen (lane i) :=
  (ridge_open i).preimage Complex.continuous_re

theorem peak_mem (i : Fin (n+1)) : peak i ∈ ridge i :=
  fun _ => ⟨peak_right.mpr,peak_left.mpr⟩

theorem ridge_unique {l : Fin (n+1)} (ha : x ∈ ridge i) (hb : x ∈ ridge l) : i = l := by
  by_contra h
  rcases lt_or_gt_of_ne h with hh|hh
  · let j : Fin n := ⟨i.val,by omega⟩
    exact ((ha j).2 le_rfl).not_ge ((hb j).1 hh).le
  let j : Fin n := ⟨l.val,by omega⟩
  exact ((hb j).2 le_rfl).not_ge ((ha j).1 hh).le

theorem ridge_gap (ha : x ∈ ridge i) (j : Fin n) : x ≠ gap j := by
  rcases lt_or_ge j.val i.val with h|h
  · exact ((ha j).1 h).ne'
  exact ((ha j).2 h).ne

theorem ridge_or_gap (n : ℕ) (x : ℝ) :
    (∃ i : Fin (n+1), x ∈ ridge i) ∨ (∃ j : Fin n, x = gap j) := by
  by_cases h : ∃ j : Fin n, x = gap j
  · exact Or.inr h
  push_neg at h
  left
  by_cases h' : ∃ j : Fin n, x < gap j
  · obtain ⟨j,hj,hm⟩ := Finite.exists_minimalFor id {j : Fin n | x < gap j} (Set.toFinite _) h'
    refine ⟨j.castSucc,fun k => ⟨fun hl => ?_,fun hl => hj.trans_le ((gap_strict n).monotone hl)⟩⟩
    exact lt_of_not_ge fun hle => (not_le_of_gt (show k < j from hl))
      (hm (lt_of_le_of_ne hle (h k)) (le_of_lt (show k < j from hl)))
  push_neg at h'
  exact ⟨Fin.last n,fun j => ⟨fun _ => lt_of_le_of_ne (h' j) (h j).symm,
    fun hh => False.elim (by simp at hh; omega)⟩⟩

end MountainPasses.Ridge
