import Detours.Build

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

/-- N n sets the number of forced swings in the middle of strip n. -/
def frequency (N : ℕ → ℕ) (n : ℕ) : ℝ := 4*π*(N n)
def mark (m i : ℕ) : ℝ := 1/4 + ((i:ℝ) + 1/2)/(4*m)
def row (n m i : ℕ) := 1 / (4*((n:ℝ)+mark m i))

variable {N : ℕ → ℕ} {n m i : ℕ} {δ : ℝ}

theorem middle (hm : 1 ≤ m) (hi : i ≤ m) : mark m i ∈ Icc (1/4:ℝ) (3/4) := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold mark
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  linarith [(div_le_iff₀ (by positivity : 0 < 4*(m:ℝ))).mpr
    (show (i:ℝ) + 1/2 ≤ 1/2 * (4*m) by linarith [Nat.cast_le (α := ℝ) |>.mpr hi])]

theorem row_bounds (hn : 32 ≤ n) (hm : 1 ≤ m) (hi : i ≤ m) :
    row n m i ∈ Ioc (0:ℝ) (1/128) ∧ row n m i ≤ 1/n := by
  have hp : 32 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := (middle hm hi).1
  unfold row
  exact ⟨⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩,
    one_div_le_one_div_of_le (by linarith) (by linarith)⟩

theorem at_row (n m i : ℕ) :
    (4 * row n m i)⁻¹ = n + mark m i := by
  rw [row,mul_one_div,inv_div]
  ring

theorem slot (n : ℕ) (hm : 1 ≤ m) (hi : i ≤ m) : cell (4 * row n m i) = n := by
  obtain ⟨h,h'⟩ := middle hm hi
  rw [cell,at_row n m i,Nat.floor_eq_iff (by positivity)]
  exact ⟨by linarith,by linarith⟩

theorem peg (hn : 32 ≤ n) (hm : 1 ≤ N n) (hi : i ≤ N n) :
    centre (dial (frequency N)) (row n (N n) i) = (-1:ℝ)^i/8 := by
  have hb := (row_bounds hn hm hi).1
  have h : 0 < (N n:ℝ) := by exact_mod_cast hm
  have hl : offset (4 * row n (N n) i) = mark (N n) i := by
    rw [offset,at_row n (N n) i,slot n hm hi,add_sub_cancel_left]
  have ha : angle (frequency N) (4 * row n (N n) i) = π/2 + (i:ℝ)*π := by
    rw [angle,slot n hm hi,hl,straight (middle hm hi),frequency,mark]
    field_simp
    ring
  rw [east_dial _ hb.1.ne',ha,Real.sin_add_nat_mul_pi,Real.sin_pi_div_two,
    smoothTransition.zero_of_nonpos (by linarith [hb.2] : 2*row n (N n) i-1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith [hb.2] : 128*row n (N n) i-1 ≤ 0)]
  ring

theorem glue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  rcases le_or_gt x 0 with h|h
  · rw [expNegInvGlue.zero_of_nonpos h];norm_num
  rw [expNegInvGlue,if_neg h.not_ge,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

theorem high_wall (hn : 32 ≤ n) (hm : 1 ≤ m) (hi : i ≤ m)
    (hd : δ ≤ exp (-16*n)) :
    δ < 400*smoothTransition (row n m i/2) := by
  have hp : 32 ≤ (n:ℝ) := by exact_mod_cast hn
  let y := row n m i
  have hy : 0 < y/2 := half_pos (row_bounds hn hm hi).1.1
  have hz : exp (-16*n) ≤ expNegInvGlue (y/2) := by
    rw [expNegInvGlue,if_neg hy.not_ge,Real.exp_le_exp]
    have hh : (y/2)⁻¹ = 8*((n:ℝ)+mark m i) := by
      rw [← at_row n m i]
      unfold y
      rw [inv_div,mul_inv]
      ring
    linarith [(middle hm hi).2]
  apply lt_of_le_of_lt (hd.trans hz)
  rw [smoothTransition,← mul_div_assoc,lt_div_iff₀ (smoothTransition.pos_denom _)]
  have hh := add_le_add (glue_le_one (y/2)) (glue_le_one (1-y/2))
  change expNegInvGlue (y/2) * _ < 400*expNegInvGlue (y/2)
  rw [mul_comm 400]
  exact mul_lt_mul_of_pos_left (by linarith) (expNegInvGlue.pos_of_pos hy)

theorem gates (hn : 32 ≤ n) (hm : 1 ≤ N n) (hd : δ ≤ exp (-16*n)) :
    Gates (dial (frequency N)) δ (row n (N n)) (N n) := by
  refine ⟨fun _ hi => (row_bounds hn hm hi).1,fun _ hi => high_wall hn hm hi hd,?_,?_⟩
  · intro i hi
    have hp : 0 < (N n:ℝ) := by exact_mod_cast hm
    have hh := (middle hm hi.le).1
    apply one_div_lt_one_div_of_lt (by positivity)
    have hu : mark (N n) i < mark (N n) (i+1) := by
      unfold mark
      gcongr;omega
    linarith
  intro i hi
  rw [peg hn hm hi,peg hn hm hi.le,pow_succ]
  rw [show (-1:ℝ)^i * -1 / 8 - (-1:ℝ)^i/8 = (-1:ℝ)^i * (-(1/4)) by ring,
      abs_mul,abs_pow]
  norm_num


def mountain (N : ℕ → ℕ) := land (dial (frequency N))

theorem both_sides (hN : ∀ n, 1 ≤ N n) : Oscillates (dial (frequency N)) := by
  intro b hb
  obtain ⟨k,hk⟩ := exists_nat_gt (1/b)
  let n := max 32 k
  have hn : 32 ≤ n := le_max_left _ _
  have hu : 1/b < (n:ℝ) := hk.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  have hh : 1/(n:ℝ) ≤ b := by
    rw [div_le_iff₀ (by linarith [(show 0 < 1/b by positivity)] : 0 < (n:ℝ)),mul_comm]
    exact ((div_lt_iff₀ hb).mp hu).le
  have hm := hN n
  have hi (i : ℕ) (h : i ≤ N n) : row n (N n) i ∈ Ioc 0 b :=
    ⟨(row_bounds hn hm h).1.1,(row_bounds hn hm h).2.trans hh⟩
  refine ⟨⟨_,hi 0 (by omega),?_⟩,⟨_,hi 1 hm,?_⟩⟩
  · rw [peg hn hm (Nat.zero_le _),pow_zero]
  rw [peg hn hm hm,pow_one,neg_div]

theorem cost_floor (ha : Slow (frequency N)) (hn : 32 ≤ n) (hm : 1 ≤ N n)
    (hd : 0 < δ) (hlt : δ ≤ exp (-16*n)) :
    (N n:ℝ)/8 ≤ L (mountain N) δ := charge (built ha) hd (gates hn hm hlt)

end Waves
end Detours
