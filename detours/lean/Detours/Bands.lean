import Detours.Classify

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff Classical
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Bands
open Waves Waves.Route


/-- Failure at even one clearance spoils an entire interval.
Index 0 denotes the first interval between the stated marks. -/
def missed (f g : Plane → ℝ) (b : ℝ) (i : ℕ) : Prop :=
  ∃ δ ∈ Icc (slack (i+33+1)) (slack (i+33)),
    8*b*L g δ < L f δ ∨ 74*b*L f δ < L g δ

def price (f : Plane → ℝ) (i : ℕ) := L f (slack (i+33))

variable {f g : Plane → ℝ} {b : ℝ} {i : ℕ}

theorem four (hf : Admissible f) (i : ℕ) : 4 ≤ price f i :=
  basic hf (slack_pos (by omega))

theorem rise (hf : Admissible f) : Monotone (price f) := by
  intro i j hij
  exact monotone_length hf (slack_pos (by omega : 0 < j+33))
    (slack_anti (by omega) (by omega))

theorem cost_of_miss (hf : Admissible f) (hg : Admissible g)
    (hx : ∀ n ≥ 33, L g (slack n) ∈ Icc (L f (slack n)/8) (74*L f (slack n)))
    (hb : 1 < b) (hm : missed f g b i) : b*price f i < price f (i+1) := by
  obtain ⟨δ,hδ,h⟩ := hm
  have h₀ := slack_pos (show 0 < i+33+1 by omega)
  have hd := h₀.trans_le hδ.1
  have lo : price f i ≤ L f δ :=
    monotone_length hf hd hδ.2
  have up : L f δ ≤ price f (i+1) := by
    unfold price; rw [show i+1+33=i+33+1 by omega]
    exact monotone_length hf h₀ hδ.1
  have gl : price f i ≤ 8*L g δ := by
    have h₁ := monotone_length hg hd hδ.2
    unfold price
    linarith [(hx (i+33) (by omega)).1]
  have gu : L g δ ≤ 74*price f (i+1) := by
    unfold price; rw [show i+1+33=i+33+1 by omega]
    exact (monotone_length hg h₀ hδ.1).trans (hx _ (by omega)).2
  have hb' : 0 < b := zero_lt_one.trans hb
  rcases h with h|h
  · linarith [mul_le_mul_of_nonneg_left gl hb'.le]
  linarith [mul_le_mul_of_nonneg_left lo hb'.le]

theorem count (hf : Admissible f) (hg : Admissible g)
    (hx : ∀ n ≥ 33, L g (slack n) ∈ Icc (L f (slack n)/8) (74*L f (slack n)))
    (hb : 1 < b) (N : ℕ) :
    ((Finset.range N).filter (missed f g b)).card * log b ≤ log (price f N) - log (price f 0) := by
  rw [← Finset.sum_boole (R:=ℝ), Finset.sum_mul,
    ← Finset.sum_range_sub (fun i => log (price f i))]
  apply Finset.sum_le_sum
  intro i _
  have h₀ : 0 < price f i := by linarith [four hf i]
  split
  · rename_i hm
    have h₁ : 0 < b := zero_lt_one.trans hb
    have h₂ := Real.log_le_log (mul_pos h₁ h₀) (cost_of_miss hf hg hx hb hm).le
    rw [Real.log_mul h₁.ne' h₀.ne'] at h₂
    linarith
  · rw [zero_mul]
    exact sub_nonneg.mpr (Real.log_le_log h₀ (rise hf (Nat.le_succ _)))


theorem negligible (hf : Admissible f) (hg : Admissible g)
    (hx : ∀ n ≥ 33, L g (slack n) ∈ Icc (L f (slack n)/8) (74*L f (slack n)))
    (hb : 1 < b) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter (missed f g b)).card : ℝ) / N)
        atTop (𝓝 0) := by
  have hl := log_pos hb
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (by positivity)
  intro a ha
  have hc : 0 < a * log b / 3 := by positivity
  obtain ⟨m, hm⟩ := eventually_atTop.1 (no_faster hf hc)
  filter_upwards [eventually_ge_atTop (max m 33)] with N hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h' : (33:ℝ) ≤ N := by exact_mod_cast (show 33 ≤ N by omega)
  have hd : 0 ≤ log (price f 0) :=
    Real.log_nonneg (show 1 ≤ price f 0 by linarith [four hf 0])
  have hc' := hm (N+33) (by omega)
  have h₀ : 0 < price f N := by linarith [four hf N]
  have ht := Real.log_le_log h₀ hc'
  rw [Real.log_exp] at ht
  push_cast at ht
  rw [div_lt_iff₀ hn]
  apply lt_of_mul_lt_mul_right _ hl.le
  have hz := mul_pos (mul_pos ha hl) (show 0 < 2*(N:ℝ) - 33 by linarith)
  linarith [count hf hg hx hb N]

/-- A single comparator works for every factor strictly above the
endpoint constants, throughout a density-one set of whole bands. -/
theorem typical (hf : Admissible f) :
    ∃ g : Plane → ℝ, Admissible g ∧ bestPass g = 400 ∧ Last.same g (Last.hill 0) ∧
      (∀ n ≥ 33, L g (slack n) ∈ Icc (L f (slack n)/8) (74*L f (slack n))) ∧
      ∀ b > (1:ℝ), Tendsto (fun N : ℕ =>
        (((Finset.range N).filter (missed f g b)).card : ℝ) / N) atTop (𝓝 0) := by
  obtain ⟨g,hg,hs,hr,hx⟩ := universal hf
  exact ⟨g,hg,hs,hr,hx,fun _ hb => negligible hf hg hx hb⟩

end Bands
end Detours
