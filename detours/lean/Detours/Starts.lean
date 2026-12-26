import Detours.Curves

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

def batch (u : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  ((j:ℝ)+1) * ∑ i ∈ Finset.range (j+1), u i t

def term (u : ℕ → ℝ → ℝ) (T : ℕ → ℝ) (j : ℕ) (t : ℝ) :=
  max (batch u j t - batch u j (T j)) 0

def pace (u : ℕ → ℝ → ℝ) (T : ℕ → ℝ) (t : ℝ) :=
  √t + ∑' j, term u T j t

variable {u : ℕ → ℝ → ℝ} {T : ℕ → ℝ} {s t : ℝ} {i j k : ℕ}

structure Starts (u : ℕ → ℝ → ℝ) (T : ℕ → ℝ) : Prop where
  data : ∀ i, Growth (u i)
  delay : ∀ j : ℕ, (j:ℝ)+1 ≤ T j
  budget : ∀ j, ∀ t ≥ T j,
    ∑ l ∈ Finset.range (j+1), batch u l t ≤ 1/((j:ℝ)+1)*t

theorem sums (hu : ∀ i, Growth (u i)) (j : ℕ) : Growth (batch u j) :=
  (combine hu (j+1)).scale (show (0:ℝ) < j+1 by positivity)

theorem choose_starts (hu : ∀ i, Growth (u i)) : ∃ T, Starts u T := by
  have he (j : ℕ) : ∃ a ≥ (j:ℝ)+1, ∀ t ≥ a,
      ∑ l ∈ Finset.range (j+1), batch u l t ≤ 1/((j:ℝ)+1)*t := by
    obtain ⟨a,ha⟩ := eventually_atTop.1 ((combine (sums hu) (j+1)).slow
      (1/((j:ℝ)+1)) (by positivity))
    exact ⟨max a (j+1),le_max_right _ _,fun t ht => ha t ((le_max_left _ _).trans ht)⟩
  choose T hT hB using he
  exact ⟨T,hu,hT,hB⟩

theorem Starts.unused (H : Starts u T) (h : t ≤ T j) : term u T j t = 0 :=
  max_eq_right (sub_nonpos.mpr ((sums H.data j).mono h))

theorem Starts.initial (H : Starts u T) (h : t ≤ (k:ℝ)) :
    pace u T t = √t + ∑ j ∈ Finset.range k, term u T j t := by
  unfold pace
  congr 1
  apply tsum_eq_sum
  intro j hj
  have hk : (k:ℝ) ≤ j := Nat.cast_le.mpr (le_of_not_gt (mt Finset.mem_range.mpr hj))
  exact H.unused (by linarith [H.delay j])

theorem Starts.cont (H : Starts u T) : Continuous (pace u T) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨k,hk⟩ := exists_nat_gt t
  have hl : Continuous (fun s : ℝ => √s + ∑ j ∈ Finset.range k, term u T j s) := by
    refine continuous_sqrt.add (continuous_finset_sum _ (fun j _ => ?_))
    exact ((sums H.data j).cont.sub continuous_const).max continuous_const
  apply hl.continuousAt.congr
  filter_upwards [eventually_lt_nhds hk] with r hr
  exact (H.initial hr.le).symm

theorem Starts.rise (H : Starts u T) (h : s ≤ t) (j : ℕ) :
    term u T j s ≤ term u T j t :=
  max_le_max (sub_le_sub ((sums H.data j).mono h) le_rfl) le_rfl

theorem Starts.mono (H : Starts u T) : Monotone (pace u T) := by
  intro s t h
  obtain ⟨k,hk⟩ := exists_nat_gt t
  rw [H.initial hk.le,H.initial (h.trans hk.le)]
  exact add_le_add (Real.sqrt_le_sqrt h) (Finset.sum_le_sum (fun j _ => H.rise h j))

theorem Starts.origin (H : Starts u T) : pace u T 0 = 0 := by
  rw [H.initial (k:=0) (by simp)]
  simp

theorem Starts.sqrt_le (H : Starts u T) (t : ℝ) : √t ≤ pace u T t := by
  obtain ⟨k,hk⟩ := exists_nat_gt t
  rw [H.initial hk.le]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => le_max_right _ _))

theorem Starts.large (H : Starts u T) : Tendsto (pace u T) atTop atTop :=
  tendsto_atTop.2 (by
    intro a
    filter_upwards [eventually_ge_atTop (a^2)] with t ht
    apply le_trans _ (H.sqrt_le t)
    apply le_trans (le_abs_self a)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ht)

end Collection
end Detours
