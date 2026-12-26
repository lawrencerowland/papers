import Water.Visits

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Fare
open Paired Paired.Sard

open Last RootRidge FixedFloor
open scoped NNReal

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open Thread (tiny_in)
variable {N R : ℝ} {n : ℕ}

namespace Visits

variable (D : Visits u d R)

theorem increasing : MonotoneOn D.V times := fun _ hy _ hz h =>
    sub_nonneg.mp ((abs_nonneg _).trans (D.pace _ hy _ hz h))

theorem side_cost (h : 4 ≤ N) (hn : N^3 ≤ n) (hu : (n:ℝ) ≤ 2*N^3)
    (hu' : 98 ≤ u) (hc : 1-gain u ≤ toll N) (hd : d ≤ fine N) :
    toll N ≤ D.V (eastRow n) - D.V (westRow n) := by
  by_contra! hs
  have hp := (fraction h).1
  have hw : westRow n ∈ shallow := shallow_turn h hn (by positivity)
  have hm : shoulder N n ∈ shallow := shallow_turn h hn (by positivity)
  have he : eastRow n ∈ shallow := shallow_turn h hn (by positivity)
  have h₁ := tiny_in hw
  have h₂ := tiny_in hm
  have h₃ := tiny_in he
  have hy := necessary_side hw (D.dry _ h₁)
  have hz := necessary_side he (D.dry _ h₃)
  rw [at_west hu' hw,abs_lt] at hy
  rw [at_east hu' he,abs_lt] at hz
  have ho := order h n
  have he' : |D.X (eastRow n)| ≤ 2*toll N := by
    have hx := D.pace _ h₁ _ h₃ (ho.1.trans ho.2)
    rw [abs_le]
    constructor <;> linarith [le_abs_self (D.X (eastRow n)-D.X (westRow n)),(toll_range h).1]
  have hm' : |D.X (shoulder N n)| ≤ 2*toll N := by
    have ha := D.pace _ h₁ _ h₂ ho.1
    have hb := D.pace _ h₂ _ h₃ ho.2
    rw [abs_le]
    constructor <;> linarith [le_abs_self (D.X (shoulder N n)-D.X (westRow n)),
      le_abs_self (D.X (eastRow n)-D.X (shoulder N n)),(toll_range h).1,
      D.increasing h₁ h₂ ho.1,D.increasing h₂ h₃ ho.2]
  have hb := D.shortfall _ ⟨hm.1.le,h₂.2⟩ _ ⟨he.1.le,h₃.2⟩ ho.2
  have he'' : 0 < mark N n := exp_pos _
  linarith only [high h hn hu hm hu' hm',low h hn hu he hu' hc he',hb,
    hd.trans (saved h hn hu),he'']

theorem increment (h : 4 ≤ N) (hn : N^3 ≤ n) (hu : (n:ℝ) ≤ 2*N^3)
    (hu' : 98 ≤ u) (hc : 1-gain u ≤ toll N) (hd : d ≤ fine N) :
    toll N ≤ D.V (eastRow n) - D.V (eastRow (n+1)) := by
  have hn' : N^3 ≤ (n+1:ℕ) := hn.trans (by push_cast;linarith)
  have hw : westRow n ∈ shallow := shallow_turn h hn (by positivity)
  have he : eastRow (n+1) ∈ shallow := shallow_turn h hn' (by positivity)
  exact (D.side_cost h hn hu hu' hc hd).trans
    (sub_le_sub_left (D.increasing (tiny_in he) (tiny_in hw) (rows_order n).1) _)

end Visits


/-- At least half of N³ full turns, each costing 1/(16384 N²).
The walker is free to backtrack and may have many visits to each row. -/
theorem raw_lower (h : 4 ≤ N) (hu : 98 ≤ u) (hc : 1-gain u ≤ toll N)
    (hd : d ≤ fine N) (hl : limited (bank u) 400 (400+d) R) : N/32768 ≤ R := by
  obtain ⟨D⟩ := visits hl
  let m := ⌈N^3⌉₊
  let k := ⌊N^3⌋₊
  let Z := fun i : ℕ => D.V (eastRow (m+i))
  have hp : 0 < N := by linarith
  have h₁ : N^3 ≤ m := Nat.le_ceil _
  have h₂ : (m:ℝ) < N^3+1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ : (k:ℝ) ≤ N^3 := Nat.floor_le (by positivity)
  have h₄ : N^3 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have ht (i : ℕ) : N^3 ≤ ↑(m+i) := by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hh (i : ℕ) : Z i ∈ Icc 0 R := D.amount _ (tiny_in
    (show eastRow (m+i) ∈ shallow from shallow_turn h (ht i) (by positivity)))
  have hs : ∑ _i ∈ Finset.range k, toll N ≤ ∑ i ∈ Finset.range k, (Z i-Z (i+1)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : (i:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have he : (↑(m+i):ℝ) ≤ 2*N^3 := by push_cast;linarith
    simpa only [Z,Nat.add_assoc] using D.increment h (ht i) he hu hc hd
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_range_sub'] at hs
  have hq := mul_le_mul_of_nonneg_right (show N^3/2 ≤ k by
    linarith [(powers h).2.1]) (toll_range h).1.le
  rw [show N^3/2 * toll N = N/32768 by unfold toll;field_simp;ring] at hq
  linarith only [hq,hs,(hh k).1,(hh 0).2]

end Water.Fare
