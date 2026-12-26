import Detours.DipStrip

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

open Water.Thread (step_half step_gap surplus)

variable {x y z δ : ℝ} {p : Plane} {N M : Plan}

def boxY := {p : Plane | p.1 ∈ Icc 0 edgeY ∧ |p.2| ≤ 3/16}

theorem box_closed : IsClosed boxY :=
  (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le continuous_snd.abs continuous_const)

theorem differs (he : Agree 2049 N M) (h : hills N p ≠ hills M p) :
    p ∈ boxY ∧ p.1 < edgeY ∧ Y p = p.1 := by
  rcases p with ⟨y,x⟩
  let w := fun N => sway (frequency N)
  have hf (N : Plan) : hills N (y,x) =
      profile3D (Last.hill (w N y)) (⟨y,x⟩:ℂ) := same_row (w N) (⟨y,x⟩:ℂ)
  rw [hf N,hf M] at h
  obtain ⟨hx,hy⟩ := small_bend (Last.limited h).2
  change |x| ≤ 3/16 at hx
  change y ∈ Ioo (0:ℝ) (1/64) at hy
  have hi : y < edgeY := by
    by_contra! hh
    have ht : cell (4*y) < 2049 := by
      have hp : 0 < 4*y := mul_pos (by norm_num) hy.1
      apply (Nat.floor_lt (inv_nonneg.mpr hp.le)).mpr
      rw [inv_lt_comm₀ hp (by norm_num)]
      unfold edgeY at hh
      push_cast;linarith
    apply h
    have hz : w N y = w M y := by
      unfold w sway angle frequency
      rw [he _ ht]
    rw [hz]
  refine ⟨⟨⟨hy.1.le,hi.le⟩,hx⟩,hi,?_⟩
  exact congrArg Prod.fst (upright hx ⟨hy.1.le,hi.le.trans (by norm_num [edgeY])⟩)

theorem all_low (N : Plan) (hp : p ∈ boxY) : 400-slackY ≤ hills N p := by
  have hy : p.1 ∈ Icc (0:ℝ) (1/128) :=
    ⟨hp.1.1,hp.1.2.trans (by norm_num [edgeY])⟩
  rw [show hills N p = _ from chart_value N ⟨hy,hp.2⟩,ground_right hy.1]
  have hu := smoothTransition.monotone (div_le_div_of_nonneg_right hp.1.2 (by norm_num : (0:ℝ) ≤ 2))
  have hv := extra_nonneg (show p.1 ∈ strip from ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hv (bump_bound _).1))
  unfold slackY;linarith

theorem low_equal (he : Agree 2049 N M) (h : slackY ≤ δ) :
    dry (hills N) (400-δ) = dry (hills M) (400-δ) := by
  ext p
  change (_ ∧ _ ≤ hills N p) ↔ (_ ∧ _ ≤ hills M p)
  by_cases hh : hills N p = hills M p
  · rw [hh]
  have hp := (differs he hh).1
  exact ⟨fun hn => ⟨hn.1,(sub_le_sub_left h 400).trans (all_low M hp)⟩,
    fun hm => ⟨hm.1,(sub_le_sub_left h 400).trans (all_low N hp)⟩⟩

theorem narrow_tip (hy : y ∈ Icc (1/160:ℝ) (1/128))
    (h : δ < slackY) (hp : p ∈ dry (hills N) (400-δ)) (he : Y p = y) :
    |p.2 - centre (sway (frequency N)) y| < amplitude + margin := by
  have hy' : y ∈ Ioc (0:ℝ) (1/64) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hs := step_gap hy'
  have hl : δ < 200*S (y/2) := by
    have hv := smoothTransition.monotone (show edgeY/2 ≤ y/8 by unfold edgeY;linarith [hy.1])
    unfold slackY at h
    linarith
  have hu := smoothTransition.nonneg (y/2)
  obtain ⟨hyx,hx,_⟩ := local_gate hp ⟨hy'.1,hy.2⟩ (by linarith) he
  by_contra! ht
  have hb : bump (p.2-centre (sway (frequency N)) y) ≤ S (y/8) := by
    apply smoothTransition.monotone
    have hq := pow_le_pow_left₀ (by norm_num [amplitude,margin]) ht 2
    rw [sq_abs] at hq
    unfold amplitude margin at hq
    linarith [hy.1]
  have hv : extra y ≤ 400 := by
    have h4 := smoothTransition.monotone (show 4*y ≤ 1/2 by linarith [hy.2])
    rw [step_half] at h4
    linarith [(surplus hy').2.2]
  have hh := mul_le_mul hv hb (bump_bound _).1 (by norm_num)
  have hd := hp.2
  rw [show p = (y,p.2) from Prod.ext hyx rfl,
    chart_value N ⟨⟨hy'.1.le,hy.2⟩,hx⟩,ground_right hy'.1.le] at hd
  linarith

end Descent
end Detours
