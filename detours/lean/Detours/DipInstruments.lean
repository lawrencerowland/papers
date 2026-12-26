import Detours.DipClose
import Detours.DipContinuous

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Waves.Route Collection Fieldwork

variable {ε : ℝ} {R : ℝ → ℝ}

theorem nearby_heights (R : ℝ → ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, Local ε (hills (altered R k)) (hills one) := by
  have h1 : Continuous foot := by unfold foot;fun_prop
  have h2 : Continuous level := by unfold level foot extra;fun_prop
  have hu : ∀ᶠ x : ℝ in 𝓝 0, x < ε ∧ 400-ε/2 < foot x ∧ level x < 400+ε/2 := by
    refine (eventually_lt_nhds he).and (Eventually.and ?_ ?_)
    · exact continuousAt_const.eventually_lt h1.continuousAt (by rw [base_mid];linarith)
    exact h2.continuousAt.eventually_lt continuousAt_const (by rw [pass_row];linarith)
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_nhdsWithin_of_eventually_nhds (s := Ioi 0) hu)
  filter_upwards [eventually_ge_atTop 2049,
    edge_limit.eventually (eventually_lt_nhds hr)] with k hk hv
  intro p hp
  have hpos : 0 < p.1 := lt_of_not_ge (fun h => hp (left_side_fixed _ _ _ h))
  have ht : p.1 ≤ edge k := le_of_not_gt (fun h => hp (same_far R hk _ h))
  obtain ⟨hl,hm,hn⟩ := hh (show p.1 ∈ Ioo (0:ℝ) r from ⟨hpos,ht.trans_lt hv⟩)
  have hd := (differs (shared_part R k).symm hp).1
  have hx : shaft p.1 p.2 := ⟨⟨hd.1.1,hd.1.2.trans (by norm_num [edgeY])⟩,hd.2⟩
  have hf (N : Plan) : |hills N p - 400| < ε/2 := by
    rw [show hills N p = _ from chart_value N hx,abs_lt]
    have hs := extra_nonneg (show p.1 ∈ strip from
      ⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩)
    have hg := bump_bound (p.2-centre (sway (frequency N)) p.1)
    unfold level at hn
    constructor
    · linarith [mul_nonneg hs hg.1]
    linarith [mul_le_of_le_one_right hs hg.2]
  exact ⟨⟨hpos,hl⟩,hf _,hf _⟩

def family (R : ℝ → ℝ) (k : ℕ) := hills (altered R k)

theorem data_copies (hR : Subpower R) : copies (family R) (hills one) := by
  refine ⟨same_line hR,?_⟩
  intro a ha
  have hp := abs_pos.mpr (sub_ne_zero.mpr ha)
  filter_upwards [nearby_heights R hp] with k h
  exact h.water hp le_rfl

theorem unattained (hR : Subpower R) (k : ℕ) : ¬ Last.feasible (family R k) 400 := by
  apply misses_exact (altered_slow hR k)
  filter_upwards [altered_tail R k] with n hn
  rw [hn];exact enough R n

theorem ref_feasible : Last.feasible (hills one) 400 := by
  obtain ⟨d,_,T,hT,_⟩ := runner
  let g := fun t => T.go (d*Down.clock t)
  have hc : Continuous g := T.lipschitz.continuous.comp
    (show Continuous (fun t => d*Down.clock t) by unfold Down.clock;fun_prop)
  have hp : g (-1) = P := by simp [g,T.start]
  have hq : g 1 = Q := by simp [g,T.stop]
  refine ⟨fun t => (g t).1,fun t => (g t).2,
    ⟨hc.fst.continuousOn,hc.snd.continuousOn,congrArg Prod.fst hp,congrArg Prod.snd hp,
      congrArg Prod.fst hq,congrArg Prod.snd hq,?_⟩,hT⟩
  intro t _
  have hi : g t ∈ frame := T.inside _
  rw [← square_eq] at hi
  exact hi

end Descent
end Detours
