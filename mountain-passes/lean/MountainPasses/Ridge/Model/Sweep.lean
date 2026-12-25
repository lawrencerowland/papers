import MountainPasses.Ridge.Model.Marks

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

/-- This small fixed curvature is used only in the reference model. -/
def base : ℝ := 1/32

theorem base_pos : 0 < base := by norm_num [base]

def Low (b : Fin n → ℝ) := ∀ j, b j ∈ Ioo (1/3:ℝ) (2/3)

def cap (u x : ℝ) := 1-base*(x-u)^2
def pit (u v x : ℝ) := v+base*(x-u)^2

def arc (b : Fin n → ℝ) (k : ℕ) : ℝ → ℝ :=
  if k % 2 = 0 then cap (loc n k)
  else pit (loc n k) (if h : k/2 < n then b ⟨k/2,h⟩ else 0)

def sweep (n k : ℕ) (x : ℝ) := smoothTransition (2*((x-loc n k)/dx n)-1/2)

def part (b : Fin n → ℝ) (k : ℕ) (x : ℝ) :=
  sweep n k x * (arc b (k+1) x - arc b k x)

def middle (b : Fin n → ℝ) (x : ℝ) :=
  arc b 0 x + ∑ k ∈ Finset.range (2*n), part b k x

theorem cap_sm (u : ℝ) : ContDiff ℝ ∞ (cap u) := by unfold cap;fun_prop
theorem pit_sm (u v : ℝ) : ContDiff ℝ ∞ (pit u v) := by unfold pit;fun_prop

theorem arc_sm (b : Fin n → ℝ) (k : ℕ) : ContDiff ℝ ∞ (arc b k) := by
  unfold arc
  split
  · exact cap_sm _
  exact pit_sm _ _

theorem arc_even (h : k%2 = 0) : arc b k = cap (loc n k) := if_pos h

theorem arc_odd (h : k%2 = 1) (hk : k < 2*n) :
    arc b k = pit (loc n k) (b ⟨k/2,by omega⟩) := by
  rw [arc, if_neg (by omega),dif_pos (by omega : k/2 < n)]

theorem arc_peak (b : Fin n → ℝ) (i : Fin (n+1)) : arc b (2*i.val) = cap (peak i) :=
  arc_even (by omega)

theorem arc_gap (b : Fin n → ℝ) (j : Fin n) : arc b (2*j.val+1) = pit (gap j) (b j) := by
  rw [arc_odd (by omega) (by omega)]
  congr 2
  exact Fin.ext (by simp; omega)

theorem sweep_sm (n k : ℕ) : ContDiff ℝ ∞ (sweep n k) :=
  smoothTransition.contDiff.comp (g := smoothTransition) (f := fun x => 2*((x-loc n k)/dx n)-1/2)
    (by fun_prop)

theorem middle_sm (b : Fin n → ℝ) : ContDiff ℝ ∞ (middle b) := by
  apply (arc_sm b 0).add
  exact ContDiff.sum (fun k _ => (sweep_sm n k).mul ((arc_sm b (k+1)).sub (arc_sm b k)))

theorem sweep_range (n k : ℕ) (x : ℝ) : sweep n k x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem sweep_mono (n k : ℕ) : Monotone (sweep n k) := by
  intro x y h
  apply smoothTransition.monotone
  have := dx_pos n
  gcongr

theorem sweep_before (h : x ≤ loc n k + dx n / 4) : sweep n k x = 0 := by
  apply smoothTransition.zero_of_nonpos
  have := dx_pos n
  field_simp
  linarith

theorem sweep_after (h : loc n (k+1) - dx n / 4 ≤ x) : sweep n k x = 1 := by
  apply smoothTransition.one_of_one_le
  have := dx_pos n
  rw [loc_step] at h
  field_simp
  linarith

theorem sum_before (b : Fin n → ℝ) (h : k = 0 ∨ loc n k - dx n / 4 ≤ x) :
    arc b 0 x + ∑ j ∈ Finset.range k, part b j x = arc b k x := by
  have he : ∑ j ∈ Finset.range k, part b j x =
      ∑ j ∈ Finset.range k, (arc b (j+1) x - arc b j x) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hh := Finset.mem_range.mp hj
    have ht := (loc_strict n).monotone (show j+1 ≤ k from hh)
    rw [part,sweep_after (by rcases h with h|h; · omega
                             linarith : loc n (j+1)-dx n/4 ≤ x),one_mul]
  rw [he,Finset.sum_range_sub (fun i => arc b i x)]
  ring

theorem sum_after (b : Fin n → ℝ) (hk : k ≤ 2*n)
    (h : k = 2*n ∨ x ≤ loc n k + dx n / 4) :
    middle b x = arc b 0 x + ∑ j ∈ Finset.range k, part b j x := by
  have he : ∑ j ∈ Finset.Ico k (2*n), part b j x = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_Ico.mp hj
    have ht := (loc_strict n).monotone hj
    have hu : x ≤ loc n j+dx n/4 := by
      rcases h with h|h
      · omega
      linarith
    rw [part,sweep_before hu,zero_mul]
  rw [middle,← Finset.sum_range_add_sum_Ico (fun j => part b j x) hk,he,add_zero]

theorem middle_on (b : Fin n → ℝ) (hk : k ≤ 2*n)
    (hl : k = 0 ∨ loc n k - dx n / 4 ≤ x) (hu : k = 2*n ∨ x ≤ loc n k + dx n / 4) :
    middle b x = arc b k x := (sum_after b hk hu).trans (sum_before b hl)

theorem middle_near (b : Fin n → ℝ) (hk : k ≤ 2*n) :
    middle b =ᶠ[𝓝 (loc n k)] arc b k := by
  have h := dx_pos n
  filter_upwards [lt_mem_nhds (show loc n k-dx n/4 < loc n k by linarith),
    gt_mem_nhds (show loc n k < loc n k+dx n/4 by linarith)] with x hl hu
  exact middle_on b hk (.inr (le_of_lt hl)) (.inr (le_of_lt hu))

theorem middle_left (b : Fin n → ℝ) (hl : x < loc n 0) :
    middle b =ᶠ[𝓝 x] cap (loc n 0) := by
  filter_upwards [gt_mem_nhds hl] with y hy
  rw [middle_on b (Nat.zero_le _) (.inl rfl)
    (.inr (by linarith [show y < loc n 0 from hy,dx_pos n])),arc_even (by decide)]

theorem middle_right (b : Fin n → ℝ) (hl : loc n (2*n) < x) :
    middle b =ᶠ[𝓝 x] cap (loc n (2*n)) := by
  filter_upwards [lt_mem_nhds hl] with y hy
  rw [middle_on b le_rfl (.inr (by linarith [show loc n (2*n) < y from hy,dx_pos n]))
    (.inl rfl),arc_even (by omega)]

theorem middle_between (b : Fin n → ℝ) (hk : k < 2*n)
    (ht : x ∈ Icc (loc n k) (loc n (k+1))) :
    middle b x = arc b k x + part b k x := by
  have hp := dx_pos n
  rw [sum_after b (show k+1 ≤ 2*n from hk) (.inr (by linarith [ht.2])),
    Finset.sum_range_succ,← add_assoc,sum_before b (.inr (by linarith [ht.1]))]

end MountainPasses.Ridge
