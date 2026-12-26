import Detours.Upper

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

open Water.Last Water.Wrap Water.Spiral
namespace Route

local notation "S" => Real.smoothTransition
variable {δ x y d : ℝ} {n m k i : ℕ} {N : Plan}

theorem between (hn : 32 ≤ n) (hm : 1 ≤ m) (hi : i ≤ m) :
    row n m i ∈ Ioo (edge (n+1)) (edge n) := by
  have hh := middle hm hi
  have h₁ := hh.1
  have hp : 32 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold row edge within
  constructor
  · apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    linarith [hh.2]
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith

theorem slack_anti (hn : 0 < n) (hk : n ≤ k) : slack k ≤ slack n :=
  mul_le_mul_of_nonneg_left (smoothTransition.monotone
    (div_le_div_of_nonneg_right (earlier hn hk) (by norm_num))) (by norm_num)

theorem serial (hn : 32 ≤ n) (hm : 1 ≤ N n) (hd : δ ≤ slack (n+1)) :
    Gates (line N) δ (row n (N n)) (N n) := by
  have h := gates hn hm (le_refl _)
  refine ⟨h.on,?_,h.order,h.apart⟩
  intro i hi
  have hl := (between hn hm hi).1
  have hh := (row_bounds hn hm hi).1
  have hp := positive (show 0 < n+1 by omega)
  apply lt_of_le_of_lt hd
  unfold slack
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact Paired.step_strict ⟨by positivity,by linarith [hh.2]⟩
    ⟨by linarith [hh.1],by linarith [hh.2]⟩ (by linarith)

theorem mandatory (hn : 32 ≤ n) (hd : δ ≤ slack n)
    (T : Trip (high N δ) P Q d) :
    ∃ t ∈ Icc (0:ℝ) d, edge n ≤ (wrap.map (T.go t)).1 ∧ total N 32 n/8 ≤ d-t := by
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨d,⟨T.nonneg,le_rfl⟩,?_,?_⟩
    · rw [T.stop,wrap.right]
      norm_num [edge,within,Q]
    simp [total]
  | succ k hk ih =>
    obtain ⟨e,he,hy,hu⟩ := ih (hd.trans (slack_anti (by omega) (Nat.le_succ _)))
    rw [add_strip _ hk]
    by_cases hm : N k = 0
    · rw [hm,Nat.cast_zero,add_zero]
      exact ⟨e,he,(earlier (by omega) (Nat.le_succ _)).trans hy,hu⟩
    have hm' : 1 ≤ N k := Nat.one_le_iff_ne_zero.mpr hm
    obtain ⟨s,hs,hs',hg⟩ := segment_cost (serial hk hm' hd) T he.1
      ((between hk hm' (Nat.zero_le _)).2.le.trans hy)
    refine ⟨s,⟨hs.1,hs.2.trans he.2⟩,?_,by linarith⟩
    rw [hs']
    exact (between hk hm' le_rfl).1.le

theorem lower (ha : Slow (frequency N)) (hn : 32 ≤ n) (hp : 0 < δ) (hd : δ ≤ slack n) :
    total N 32 n/8 ≤ L (mountain N) δ := by
  have hw := built ha
  have ht := (attained (valid_land hw) hp).1
  rw [summit_pass hw] at ht
  obtain ⟨t,htt,_,he⟩ := mandatory (N := N) hn hd ht.some
  exact he.trans (sub_le_self _ htt.1)

theorem sandwich (ha : Slow (frequency N)) (hn : 32 ≤ n) :
    L (mountain N) (slack n) ∈
      Icc (total N 32 n/8) (265+6*total N 16 n) :=
  ⟨lower ha hn (slack_pos (by omega)) le_rfl,upper ha (by omega) le_rfl⟩

end Route
end Waves
end Detours
