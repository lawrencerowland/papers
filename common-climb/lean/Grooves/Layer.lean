import Grooves.Dome
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Spec
variable (s : Spec) {x y u v : ℝ}

/-- The join used to add one dome and its spur to the common base. -/
def layer (b d j : ℝ) := joinH s.gap (joinH s.gap b d) j

@[fun_prop] theorem layer_smooth {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f g h : α → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun p => s.layer (f p) (g p) (h p)) :=
  (joinH_smooth _).comp (((joinH_smooth _).comp (hf.prodMk hg)).prodMk hh)

theorem layer_lip {a b c d j k r : ℝ} (ha : |a-b| ≤ r) (hc : |c-d| ≤ r)
    (hj : |j-k| ≤ r) : |s.layer a c j-s.layer b d k| ≤ r :=
  joinH_lip s.gp (joinH_lip s.gp ha hc) hj

theorem layer_mono {a b c d j k : ℝ} (ha : a ≤ b) (hc : c ≤ d)
    (hj : j ≤ k) : s.layer a c j ≤ s.layer b d k :=
  joinH_mono s.gp (joinH_mono s.gp ha hc) hj

theorem layer_ge (b d j : ℝ) : b ≤ s.layer b d j :=
  (((le_max_left _ _).trans (joinH_bounds s.gp b d).1).trans (le_max_left _ _)).trans
    (joinH_bounds s.gp _ _).1

theorem layer_low {b d j : ℝ} (hb : 0 ≤ b) (hd : d ≤ -s.η) (hj : j ≤ -10) :
    s.layer b d j = b := by
  rw [layer,joinH_left s.gp (show d+s.gap ≤ b by linarith [s.gap_le,s.hp]),
    joinH_left s.gp (show j+s.gap ≤ b by linarith [s.gap_le,s.small])]

theorem layer_ridge {b d j : ℝ} (hd : d+s.gap ≤ b) (hj : j+s.gap ≤ b) :
    s.layer b d j = b := by rw [layer,joinH_left s.gp hd,joinH_left s.gp hj]

theorem layer_peak {b d j : ℝ} (hb : b+s.gap ≤ d) (hj : j+s.gap ≤ d) :
    s.layer b d j = d := by rw [layer,joinH_right s.gp hb,joinH_left s.gp hj]

theorem layer_spur {b d j : ℝ} (h : b+3*s.gap ≤ j) :
    s.layer b d j = joinH s.gap d j := by
  rcases le_total (b+s.gap) d with h₁|h₁
  · rw [layer,joinH_right s.gp h₁]
  have hd : d+s.gap ≤ j := by linarith [s.gp]
  have hmax := max_le (le_add_of_nonneg_right s.gp.le) h₁
  have hm : joinH s.gap b d+s.gap ≤ j := by
    linarith [(joinH_bounds s.gp b d).2]
  rw [layer,joinH_right s.gp hm,joinH_right s.gp hd]

theorem layer_strict {b b' d d' j j' : ℝ} (hb : 0 ≤ b) (hh : b < b') (hj : j < j')
    (hd : d < d' ∨ d = -s.η) : s.layer b d j < s.layer b' d' j' := by
  refine joinH_strict s.gp ?_ hj
  rcases hd with ht|he
  · exact joinH_strict s.gp hh ht
  rw [joinH_left s.gp (by linarith [s.gap_le,s.hp] : d+s.gap ≤ b)]
  exact hh.trans_le ((le_max_left _ _).trans (joinH_bounds s.gp _ _).1)

theorem layer_peak_near {b d j : ℝ} (hb : b ≤ 401) (hd : 402 ≤ d) (hj : j ≤ 401) :
    s.layer b d j = d :=
  s.layer_peak (by linarith [s.gap_le,s.small]) (by linarith [s.gap_le,s.small])

theorem belt_nn (x y : ℝ) : 0 ≤ s.belt (x,y) := by
  rcases lt_or_ge |x| 2 with hx|hx
  · rcases lt_or_ge |y| 2 with hy|hy
    · exact (s.belt_pos hx hy).le
    rw [s.belt_rim (Or.inr hy)]
  rw [s.belt_rim (Or.inl hx)]

end Spec

end Sharp
end Grooves
