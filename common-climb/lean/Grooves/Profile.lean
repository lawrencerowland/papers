import Climb.Peak
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Climb
namespace Grooves

local notation "S" => Real.smoothTransition

/-- Oscillation in the squared radial variable, in metres. -/
structure Pulse where
  b : ℝ → ℝ
  smooth : ContDiff ℝ ∞ b
  bounds : ∀ z, b z ∈ Icc (0:ℝ) 6
  low : ∀ z, z ≤ 1/200 → b z = 0
  high : ∀ z, 1/32 ≤ z → b z = 0

def taper (z : ℝ) := S (200*z-1)*S (100*(1/32-z))

def waves (n : ℕ) (a z : ℝ) :=
  a*taper z*((1-Real.cos ((100*z-1)*n*(2*Real.pi)))/2)

theorem taper_bounds (z : ℝ) : taper z ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
  mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

def train (n : ℕ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 6) : Pulse where
  b := waves n a
  smooth := by
    have hs : ContDiff ℝ ∞ S := smoothTransition.contDiff
    unfold waves taper
    fun_prop
  bounds z := by
    obtain ⟨hu,hv⟩ := taper_bounds z
    have h := mul_nonneg ha.1 hu
    unfold waves
    refine ⟨mul_nonneg h (by linarith [Real.cos_le_one ((100*z-1)*n*(2*π))]),?_⟩
    exact (mul_le_of_le_one_right h
      (by linarith [Real.neg_one_le_cos ((100*z-1)*n*(2*π))])).trans
      ((mul_le_of_le_one_right ha.1 hv).trans ha.2)
  low z hz := by
    simp [waves,taper,smoothTransition.zero_of_nonpos (show 200*z-1 ≤ 0 by linarith)]
  high z hz := by
    rw [waves,taper,smoothTransition.zero_of_nonpos (show 100*(1/32-z) ≤ 0 by linarith)]
    ring

def mark (n : ℕ) (s : ℝ) := (1+s/n)/100

variable {n i : ℕ} {a : ℝ}

theorem mark_inc (hn : 0 < n) : StrictMono (mark n) := by
  intro x y h
  exact div_lt_div_of_pos_right (add_lt_add_left
    (div_lt_div_of_pos_right h (by exact_mod_cast hn : (0:ℝ) < n)) _) (by norm_num)

theorem mark_last (hn : 0 < n) : mark n n = 1/50 := by
  rw [mark,div_self (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)]
  norm_num

theorem rim_zero (ha : a ∈ Icc (0:ℝ) 6) (hn : 0 < n) (i : ℕ) :
    (train n ha).b (mark n i) = 0 := by
  change waves n a _ = _
  have h : (100*mark n i-1)*(n:ℝ) = i := by
    have h0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold mark
    field_simp
    ring
  rw [waves,h,Real.cos_nat_mul_two_pi]
  ring

theorem groove_peak (ha : a ∈ Icc (0:ℝ) 6) (hi : i < n) :
    (train n ha).b (mark n (i+1/2)) = a := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hs : (i:ℝ)+1/2 < n := by
    have h : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    linarith
  have h0 := (mark_inc hn).monotone (by positivity : (0:ℝ) ≤ (i:ℝ)+1/2)
  rw [show mark n 0 = 1/100 by simp [mark]] at h0
  have h1 := mark_inc hn hs
  rw [mark_last hn] at h1
  set z := mark n (i+1/2)
  have ht : taper z = 1 := by
    rw [taper,smoothTransition.one_of_one_le (show 1 ≤ 200*z-1 by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 100*(1/32-z) by linarith),one_mul]
  have h : (100*z-1)*(n:ℝ)*(2*π) = (i:ℝ)*(2*π)+π := by
    have hN : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold z mark
    field_simp
    ring
  change waves n a z = _
  rw [waves,ht,h,Real.cos_add_pi,Real.cos_nat_mul_two_pi]
  ring

end Grooves
