import Grooves.Gate
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Fan
variable (A : Fan) {j i : ℕ} {x y z : ℝ} {u v p q : Plane}

variable {a K M : ℝ}

def Angular (a K : ℝ) (f : Plane → ℝ) :=
  ∀ p q, a ≤ rho p → a ≤ rho q →
    |f (direction p)-f (direction q)| ≤ K*euclidean.step p q

theorem larger {f : Plane → ℝ} (hf : Angular a K f) (h : K ≤ M) : Angular a M f :=
  fun p q hp hq => (hf p q hp hq).trans
    (mul_le_mul_of_nonneg_right h ((abs_nonneg _).trans (euclidean.horiz _ _)))

theorem angular_bound (ha : 0 < a) {f : Plane → ℝ}
    (hf : ∀ u ∈ unitBox, ContDiffAt ℝ ∞ f u) : ∃ K : ℝ, 0 ≤ K ∧ Angular a K f := by
  obtain ⟨B,hB,hh⟩ := smooth_bound hf
  refine ⟨B*(2/a),by positivity,?_⟩
  intro p q hp hq
  apply (hh _ (in_unitBox (dir_unit (ha.trans_le hp))) _
    (in_unitBox (dir_unit (ha.trans_le hq)))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (dir_lip ha hp hq) hB

def Controls (a K : ℝ) (j : ℕ) :=
  Angular a K (fun u => A.shift j u.1) ∧
  Angular a K (fun u => A.shift (j+1) u.1) ∧ Angular a K (A.opening j)

theorem increase (hk : A.Controls a K j) (h : K ≤ M) : A.Controls a M j :=
  ⟨larger hk.1 h,larger hk.2.1 h,larger hk.2.2 h⟩

theorem one_control (ha : 0 < a) (hj : j < A.J) : ∃ K, 0 ≤ K ∧ A.Controls a K j := by
  have hs : ∀ i : ℕ, ∃ K, 0 ≤ K ∧ Angular a K (fun u => A.shift i u.1) :=
    fun i => angular_bound ha (fun _ _ => by fun_prop)
  obtain ⟨b,hb,h₁⟩ := hs j
  obtain ⟨c,hc,h₂⟩ := hs (j+1)
  obtain ⟨d,hd,h₃⟩ := angular_bound ha (fun _ => A.opening_smoothAt hj)
  exact ⟨b+c+d,by positivity,larger h₁ (by linarith),larger h₂ (by linarith),larger h₃ (by linarith)⟩

theorem controls (ha : 0 < a) : ∃ K, 0 ≤ K ∧ ∀ j < A.J, A.Controls a K j := by
  suffices ∀ n ≤ A.J, ∃ K, 0 ≤ K ∧ ∀ j < n, A.Controls a K j from this _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨0,le_rfl,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    intro hn
    obtain ⟨b,hb,h₁⟩ := ih (by omega)
    obtain ⟨c,hc,h₂⟩ := A.one_control ha hn
    refine ⟨b+c,by positivity,?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
    · exact A.increase (h₁ _ h) (by linarith)
    exact A.increase h₂ (by linarith)

end Fan

end Sharp
end Grooves
