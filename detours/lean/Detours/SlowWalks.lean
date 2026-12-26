import Detours.OneSurvey

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

variable {B : ℝ → ℝ} {f : Plane → ℝ}

theorem no_route_rise (hf : Admissible f) (hp : bestPass f = 400)
    (hn : 400 ∉ floors f) : Tendsto (L f) (𝓝[>] 0) atTop := by
  apply Filter.tendsto_atTop.2
  intro D
  obtain ⟨ε,hε,hu⟩ := Water.Detour.unbounded hf.smooth.continuous hn D
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hd
  have ht := (attained hf hd.1).1
  rw [hp] at ht
  exact (hu _ ⟨hd.1,hd.2.le⟩ _ ht).le

def room (B : ℝ → ℝ) (n k : ℕ) :=
  ∀ d ∈ Ioc (0:ℝ) (slack (max 1 (n-1))), ((k:ℝ)+1)^2 ≤ B d

open scoped Classical
def steps (B : ℝ → ℝ) (n : ℕ) :=
  Nat.findGreatest (room B n) n

theorem room_mono (B : ℝ → ℝ) : Monotone (steps B) := by
  intro i j h
  unfold steps
  apply (Nat.findGreatest_mono_right (room B i) h).trans
  apply Nat.findGreatest_mono_left
  intro k hk d hd
  exact hk d ⟨hd.1,hd.2.trans (slack_anti (by omega) (by omega))⟩

theorem ample (h : Tendsto B (𝓝[>] 0) atTop) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, room B n k := by
  obtain ⟨d,hd,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.eventually (eventually_ge_atTop (((k:ℝ)+1)^2)))
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((tendsto_nhdsWithin_iff.mp levels_down).1.eventually (eventually_lt_nhds hd))
  filter_upwards [eventually_gt_atTop m] with n hn
  exact fun x hx => hb ⟨hx.1,hx.2.trans_lt (hm _ (by omega))⟩

theorem many_steps (h : Tendsto B (𝓝[>] 0) atTop) : Tendsto (steps B) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k,ample h k] with n hn he
  exact Nat.le_findGreatest hn he

theorem few_steps (B : ℝ → ℝ) : slowCount (steps B) := by
  intro c hc
  filter_upwards [linear_price 1 hc] with n hn
  rw [one_mul] at hn
  exact le_trans (Nat.cast_le.mpr (Nat.findGreatest_le _)) hn

theorem reads (h : Tendsto B (𝓝[>] 0) atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ δ ∈ Ioc (0:ℝ) (slack n), (((steps B (n+1)):ℝ)+1)^2 ≤ B δ := by
  filter_upwards [eventually_ge_atTop 1,(tendsto_add_atTop_nat 1).eventually (ample h 0)]
    with n hn he
  have hb : room B (n+1) (steps B (n+1)) :=
    Nat.findGreatest_spec (P:=room B (n+1)) (Nat.zero_le _) he
  simpa [room,max_eq_right hn] using hb

theorem windows {P : ℝ → Prop}
    (h : ∀ᶠ n : ℕ in atTop, ∀ δ ∈ Icc (slack (n+1)) (slack n), P δ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), P δ := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  have hx : Levels (fun n => 400-slack (n+1)) := by
    refine ⟨strictMono_nat_of_lt_succ (fun n => sub_lt_sub_left (shrink (Nat.succ_pos n)) _),
      fun n => sub_lt_self _ (slack_pos (Nat.succ_pos n)),?_⟩
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(400:ℝ))).sub
      ((tendsto_nhdsWithin_iff.mp levels_down).1.comp (tendsto_add_atTop_nat 1))
  filter_upwards [Ioo_mem_nhdsGT (slack_pos (Nat.succ_pos k))] with δ hd
  obtain ⟨n,ha,hb⟩ := hx.covers (sub_le_sub_left
    (hd.2.le.trans (slack_anti (by omega : 0 < 0+1) (by omega))) _) (sub_lt_self _ hd.1)
  change 400-slack (n+1) ≤ 400-δ at ha
  change 400-δ < 400-slack (n+1+1) at hb
  have hn : k ≤ n+1 := by
    by_contra! hh
    linarith [hd.2,slack_anti (by omega : 0 < n+1+1) (by omega : n+1+1 ≤ k+1)]
  exact hk _ hn δ ⟨by linarith,by linarith⟩

end Collection
end Detours
