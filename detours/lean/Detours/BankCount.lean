import Detours.BankTurns

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Descent (extreme amplitude sway Y Y_left Y_right)
open Ridge (centre)

variable {N : Plan} {k n : ℕ} {δ d τ : ℝ}

theorem ordered (ha : Slow (frequency N)) (hb : max 256 k ≤ n)
    (hm : 1 ≤ N n) (hd : δ ≤ exp (-16*n))
    (T : Journey N k δ d τ) :
    (N n:ℝ)*τ ≤ d := by
  have hn : 32 ≤ n := by omega
  let w := sway (frequency N)
  let u := row n (N n)
  have hu' (i : ℕ) (hi : i ≤ N n) : close k (u i) := by
    have hp : 256 ≤ (n:ℝ) := by exact_mod_cast (show 256 ≤ n by omega)
    have hk : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    have hh := row_bounds hn hm hi
    have ht : u i ≤ 1/n := hh.2
    have hz : 0 < (n:ℝ) := by linarith
    exact ⟨⟨hh.1.1,ht.trans (one_div_le_one_div_of_le (by norm_num) hp)⟩,by
      apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans
      rw [← mul_div_assoc,mul_one]
      exact (div_le_one hz).mpr hk⟩
  have hg := gates hn hm hd
  have hc := visit T
  have h0 : (Y ∘ T.go) 0 = -1 := by simp [T.start]
  have hq : (Y ∘ T.go) d = 1 := by simp [T.stop]
  have hi (i : ℕ) (hi : i ≤ N n) :
      ∃ t ∈ Icc (0:ℝ) d, Y (T.go t) = u i ∧ (i:ℝ)*τ ≤ d-t := by
    induction i with
    | zero =>
      have hs := hg.on 0 hi
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc T.nonneg hc
        (show u 0 ∈ Icc ((Y ∘ T.go) 0) ((Y ∘ T.go) d) by
          rw [h0,hq];exact ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hs.1.le,
            hs.2.trans (by norm_num)⟩)
      exact ⟨t,ht,he,by push_cast;linarith [ht.2]⟩
    | succ i ih =>
      have hl : i < N n := hi
      obtain ⟨t,ht,he,hcst⟩ := ih hl.le
      obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc le_rfl ht.2))
        (show u (i+1) ∈ Icc ((Y ∘ T.go) 0) ((Y ∘ T.go) t) from
          ⟨h0.trans_le ((by norm_num : (-1:ℝ) ≤ 0).trans (hg.on _ hi).1.le),
            (hg.order i hl).le.trans_eq he.symm⟩)
      have heq : centre w (u (i+1)) = - centre w (u i) := by
        rw [show w = sway (frequency N) from rfl,show u = row n (N n) from rfl,
          extreme hn hm hi,extreme hn hm hl.le,pow_succ];ring
      have ha' : |centre w (u i)| = amplitude := by
        change |centre (sway (frequency N)) (row n (N n) i)| = _
        rw [extreme hn hm hl.le,abs_mul,abs_pow]
        norm_num [amplitude]
      have hp : (n:ℝ) ≤ (4*u i)⁻¹ := by
        unfold u;rw [at_row];linarith [(middle hm hl.le).1]
      have hu : (4*u (i+1))⁻¹ ≤ n+1 := by
        unfold u;rw [at_row];linarith [(middle hm hi).2]
      have hn' : swing N (u (i+1)) = -swing N (u i) := by
        rw [same_swing _ (hu' _ hi).1.2,same_swing _ (hu' _ hl.le).1.2];exact heq
      have ht' : |swing N (u i)| = amplitude := by
        rw [same_swing _ (hu' _ hl.le).1.2];exact ha'
      have hh := step_time ha T hs.1 hs.2 ht.2 (hu' _ hl.le) (hg.on _ hi).1
        (hg.order i hl).le he hs' (hg.low _ hi) hn' ht' hn hp hu hd
      exact ⟨s,⟨hs.1,hs.2.trans ht.2⟩,hs',by push_cast;linarith⟩
  obtain ⟨t,ht,_,hh⟩ := hi (N n) le_rfl
  linarith [ht.1]

end Bank
end Detours
