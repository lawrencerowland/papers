import Detours.BankCount

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bank


open Waves Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Descent (D attained_D fits_iff lateral)

variable {N : Plan} {k n : ℕ} {R : ℝ → ℝ} {δ : ℝ}

theorem many (hR : Subpower R) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) < schedule R n := by
  filter_upwards [sized hR zero_lt_one] with n hn
  rw [schedule,Nat.cast_add,Nat.cast_one]
  apply lt_of_le_of_lt _ (Nat.lt_floor_add_one _)
  exact le_mul_of_one_le_right (Nat.cast_nonneg n) (le_add_of_nonneg_right hn.1)

theorem beyond (hR : Subpower R) (k : ℕ) :
    ¬ Last.feasible (mapHill (schedule R) (slide k)) 400 := by
  intro hf
  obtain ⟨τ,ht,⟨T⟩⟩ := walk_clock hf
  obtain ⟨n,⟨hn,hm⟩,hd⟩ := (((eventually_ge_atTop (max 256 k)).and (many hR)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2/τ)))).exists
  have hc := ordered (slow_schedule hR) hn (enough R n) (exp_pos _).le T
  exact ((div_lt_iff₀ ht).mp (hd.trans hm)).not_ge hc

theorem lower (ha : Slow (frequency N)) (hb : max 256 k ≤ n)
    (hm : 1 ≤ N n) (hp : 0 < δ) (hd : δ ≤ exp (-16*n)) :
    (N n:ℝ)/2048 ≤ D (mapHill N (slide k)) δ := by
  have hf := ok_hill ha (moving_slider k)
  have h := fits_iff.mp (attained_D hf hp).1
  rw [pass_at _ (moving_slider k),show (800:ℝ)-400=400 by norm_num] at h
  obtain ⟨T,hT⟩ := h
  let hh : Journey N k δ (D (mapHill N (slide k)) δ) (1/2048) :=
    ⟨T.go,T.nonneg,T.start,T.stop,T.lipschitz.continuous.continuousOn,hT,
      fun _ _ _ hst _ h => (lateral T hst).trans h.le⟩
  have h' := ordered ha hb hm hd hh
  linarith

theorem steep (hR : Subpower R) (k : ℕ) (C : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, C * (1+|R δ|) < D (mapHill (schedule R) (slide k)) δ := by
  filter_upwards [rising.eventually (sized hR zero_lt_one),
    rising.eventually (eventually_ge_atTop (max 256 k)),
    (tendsto_natCast_atTop_atTop.comp rising).eventually (eventually_ge_atTop (2048*C)),
    Ioo_mem_nhdsGT zero_lt_one] with δ hs hn hc hd
  have hw := Waves.covered hd.1 hd.2
  have h1 : 2048*C ≤ (index δ:ℝ) := hc
  have h2 := hs.2.2 _ hw
  apply lt_of_lt_of_le _ (lower (slow_schedule hR) hn (enough R _) hd.1 hw.2)
  rw [lt_div_iff₀ (by norm_num),schedule,Nat.cast_add,Nat.cast_one]
  apply lt_of_le_of_lt _ (Nat.lt_floor_add_one _)
  rw [show C * (1+|R δ|) * 2048 = 2048*C*(1+|R δ|) by ring]
  exact mul_le_mul h1 (add_le_add le_rfl h2) (by positivity) (Nat.cast_nonneg _)

end Bank
end Detours
