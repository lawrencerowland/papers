import Detours.Pace

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

structure Grid (t : ℕ → ℝ) : Prop where
  rise : StrictMono t
  large : Tendsto t atTop atTop
  fast : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, C*n ≤ t n

def fine (t : ℕ → ℝ) (u : ℝ → ℝ) :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, u (t (n+1)) - u (t n) ≤ c

variable {u : ℕ → ℝ → ℝ} {T t : ℕ → ℝ}

theorem Starts.invert (H : Starts u T) : ∃ t : ℕ → ℝ, ∀ n, pace u T (t n) = (n:ℝ) := by
  have h (n : ℕ) : ∃ s, pace u T s = (n:ℝ) := by
    obtain ⟨s,hs,hn⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (H.large.eventually (eventually_ge_atTop (n:ℝ)))).exists
    obtain ⟨z,_,hz⟩ := intermediate_value_Icc hs H.cont.continuousOn
      (show (n:ℝ) ∈ Icc (pace u T 0) (pace u T s) from
        ⟨H.origin.le.trans (Nat.cast_nonneg _),hn⟩)
    exact ⟨z,hz⟩
  choose t ht using h
  exact ⟨t,ht⟩

theorem Starts.grid (H : Starts u T) (h : ∀ n, pace u T (t n) = (n:ℝ)) : Grid t := by
  have hl : Tendsto t atTop atTop := by
    refine tendsto_atTop.2 (fun a => ?_)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (pace u T a))]
      with n hn
    exact le_of_not_gt (fun he => hn.not_ge ((h n).ge.trans (H.mono he.le)))
  refine ⟨?_,hl,?_⟩
  · intro i j hij
    by_contra! he
    have := H.mono he
    rw [h,h] at this
    exact (Nat.cast_lt.mpr hij).not_ge this
  intro C
  by_cases hc : 0 < C
  · filter_upwards [hl.eventually (H.small (1/C) (by positivity))] with n hn
    rw [h,one_div,inv_mul_eq_div,le_div_iff₀ hc,mul_comm] at hn
    exact hn
  filter_upwards [hl.eventually (eventually_ge_atTop 0)] with n hn
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (Nat.cast_nonneg _)) hn

theorem Starts.refine_all (H : Starts u T) (h : ∀ n, pace u T (t n) = (n:ℝ)) (i : ℕ) :
    fine t (u i) := by
  intro c hc
  obtain ⟨k,hk⟩ := exists_nat_gt (1/c)
  let j := max k i
  have hj : 1 < ((j:ℝ)+1)*c := by
    have h' : 1/c < (j:ℝ) := hk.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    linarith [(div_lt_iff₀ hc).mp h']
  have g := H.grid h
  filter_upwards [g.large.eventually (eventually_ge_atTop (T j))] with n hn
  have ha := H.cost (le_max_right k i) hn (g.rise.monotone (Nat.le_succ n))
  rw [h,h,Nat.cast_succ] at ha
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)+1 by positivity)
  exact ha.trans (by linarith)

/-- From sufficiently small increments to a negligible mean growth rate. -/
theorem small_values {v : ℝ → ℝ} (h : fine t v) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, v (t n) ≤ c*n := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h (c/2) (by positivity))
  have hh (n : ℕ) (hn : m ≤ n) : v (t n) ≤ v (t m)+c/2*n := by
    induction n,hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ n hn ih =>
      rw [Nat.cast_add,Nat.cast_one]
      linarith [hm n hn]
  filter_upwards [eventually_ge_atTop m,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*v (t m)/c))] with n hn ha
  linarith [hh n hn,(div_le_iff₀ hc).mp ha]

theorem common_grid {R : ℕ → ℝ → ℝ} (h : ∀ i, Target (R i)) :
    ∃ t, Grid t ∧ ∀ i, fine t (logs (R i)) := by
  obtain ⟨T,H⟩ := choose_starts (fun i => (h i).grows)
  obtain ⟨t,ht⟩ := H.invert
  exact ⟨t,H.grid ht,H.refine_all ht⟩

end Collection
end Detours
