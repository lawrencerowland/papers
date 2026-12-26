import Detours.Between

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff Classical
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Pattern
open Waves Waves.Route

variable {e : ℕ → ℕ} {lead : ℕ → Bool} {i n : ℕ} {f g : Plane → ℝ}

def balance (f : Plane → ℝ) (i : ℕ) := log (L f (slack (anchor i)))

theorem positive_price (hf : Admissible f) (i : ℕ) : 0 < L f (slack (anchor i)) := by
  have hs := slack_pos (show 0 < anchor i by unfold anchor; omega)
  linarith [basic hf hs]

theorem gain (hf : Admissible f) (i : ℕ) : 0 ≤ balance f (i+1) - balance f i := by
  have hl : 0 < anchor (i+1) := by unfold anchor;omega
  exact sub_nonneg.mpr (Real.log_le_log (positive_price hf i)
    (monotone_length hf (slack_pos hl)
      (slack_anti (by unfold anchor;omega) (by unfold anchor;omega))))

theorem paid (hf : Admissible f) (hg : Admissible g)
    (ha : L f (slack (anchor i)) ≤ 64 * L g (slack (anchor i)))
    (h : 64*(2:ℝ)^n*L g (slack (innerMark i)) ≤ L f (slack (innerMark i))) :
    n * log 2 ≤ balance f (i+1) - balance f i := by
  have hi : 0 < anchor i := by unfold anchor; omega
  have hj : 0 < innerMark i := by unfold innerMark anchor;omega
  have hk : 0 < anchor (i+1) := by unfold anchor;omega
  have hv := monotone_length hg (slack_pos hj)
    (slack_anti hi (show anchor i ≤ innerMark i by unfold innerMark;omega))
  have hw := monotone_length hf (slack_pos hk)
    (slack_anti hj (show innerMark i ≤ anchor (i+1) by unfold innerMark anchor;omega))
  have hw' : L f (slack (anchor i)) ≤ 64 * L g (slack (innerMark i)) := by linarith
  have hb : (2:ℝ)^n * L f (slack (anchor i)) ≤ L f (slack (anchor (i+1))) := by
    linarith [mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ (2:ℝ)^n)]
  have ha' := positive_price hf i
  have ht := Real.log_le_log (mul_pos (by positivity) ha') hb
  rw [Real.log_mul (by positivity) ha'.ne',Real.log_pow] at ht
  unfold balance
  linarith

theorem total_cost (hf : Admissible f) (hg : Admissible g) (ha : atMarks f g)
    (h : instruction e lead f g) (N : ℕ) :
    ((∑ i ∈ Finset.range N, e i : ℕ):ℝ) * log 2 ≤ balance f N + balance g N := by
  have h₀ (f : Plane → ℝ) (hf : Admissible f) : 0 ≤ balance f 0 :=
    Real.log_nonneg (le_trans (by norm_num : (1:ℝ) ≤ 4)
      (basic hf (slack_pos (by unfold anchor;omega))))
  apply le_trans _ (show (balance f N - balance f 0) + (balance g N - balance g 0) ≤ _
    by linarith [h₀ f hf,h₀ g hg])
  rw [Nat.cast_sum,Finset.sum_mul,← Finset.sum_range_sub,← Finset.sum_range_sub (balance g),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := gain hf i
  have h₂ := gain hg i
  rcases Nat.eq_zero_or_pos (e i) with hz|hp
  · rw [hz,Nat.cast_zero,zero_mul]
    exact add_nonneg h₁ h₂
  have hh := h i hp
  split at hh
  · exact le_add_of_le_of_nonneg (paid hf hg (ha i).1 hh) h₂
  exact le_add_of_nonneg_of_le h₁ (paid hg hf (ha i).2 hh)

/-- This direction holds for completely unrelated records, even if
we impose no bound on overshoot away from the anchors. -/
theorem necessary (hf : Admissible f) (hg : Admissible g) (ha : atMarks f g)
    (h : instruction e lead f g) : sparse e := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  apply tendsto_order.2
  constructor
  · intro a ha'
    exact Eventually.of_forall fun _ => ha'.trans_le (by positivity)
  intro a ha'
  let c := a * log 2 / 12
  have hc : 0 < c := by unfold c;positivity
  have ht (f : Plane → ℝ) (hf : Admissible f) :
      ∀ᶠ N : ℕ in atTop, balance f N ≤ c * (33+2*N) := by
    obtain ⟨m,hm⟩ := eventually_atTop.1 (no_faster hf hc)
    filter_upwards [eventually_ge_atTop m] with N hN
    have hh := Real.log_le_log (positive_price hf N) (hm _ (by unfold anchor;omega))
    rw [Real.log_exp] at hh
    simpa only [balance,anchor,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul] using hh
  filter_upwards [ht f hf,ht g hg,eventually_ge_atTop 33] with N hN hN' hn
  have hn' : (33:ℝ) ≤ N := by exact_mod_cast hn
  have hn₀ : 0 < (N:ℝ) := by linarith
  rw [div_lt_iff₀ hn₀]
  apply lt_of_mul_lt_mul_right _ hl.le
  have hy := mul_pos hc (show 0 < 8*(N:ℝ) - 66 by linarith)
  unfold c at hN hN' hy
  linarith [total_cost hf hg ha h N]

theorem prescribed (e : ℕ → ℕ) (lead : ℕ → Bool) :
    sparse e ↔ ∃ f g : Plane → ℝ, Last.alternatives f 1 ∧ Last.alternatives g 1 ∧
      Last.same f (Last.hill 0) ∧ Last.same g (Last.hill 0) ∧
      atMarks f g ∧ instruction e lead f g ∧ overshoot e f g := by
  refine ⟨fun h => produce h lead,?_⟩
  rintro ⟨f,g,hf,hg,_,_,ha,h,_⟩
  exact necessary hf.1 hg.1 ha h

end Pattern
end Detours
