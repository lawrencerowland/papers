import Detours.Compression

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

variable {t : ℕ → ℝ} {ε δ : ℝ} {f : Plane → ℝ} {h : ℝ → ℝ}

structure Align (t : ℕ → ℝ) (ε : ℝ) (h : ℝ → ℝ) : Prop extends Relabel h where
  fixed : ∀ s, ε ≤ |s-400| → h s = s
  near : ∀ s, |h s - s| < ε
  high : ∀ s ≥ 600, h s = s
  knots : ∀ᶠ n : ℕ in atTop, h (400-slack n) = 400-depths t n

theorem Grid.change (G : Grid t) (he : 0 < ε) : ∃ h, Align t ε h := by
  let r := min (ε/3) 1
  have hr : 0 < r := lt_min (by positivity) zero_lt_one
  have hsmall : r ≤ 1 := min_le_right _ _
  have hb : 2*r < ε := by linarith [show r ≤ ε/3 from min_le_left _ _]
  obtain ⟨A,hA,ha,hb'⟩ := ((eventually_gt_atTop 0).and (((tendsto_nhdsWithin_iff.mp levels_down).1.eventually
    (eventually_lt_nhds hr)).and ((tendsto_nhdsWithin_iff.mp G.falls).1.eventually
      (eventually_lt_nhds hr)))).exists
  let x := insert_start slack r A
  let y := insert_start (depths t) r A
  have hx : Levels x := insert_levels levels_down (fun _ => slack_pos) (fun _ => shrink)
    hr (by rw [add_comm]; exact (shrink hA).trans ha)
  have hy : Levels y := insert_levels G.falls (fun _ _ => Real.exp_pos _)
    (fun n _ => G.decreases (Nat.lt_succ_self n))
    hr ((G.decreases (by omega : A < 1+A)).trans hb')
  obtain ⟨H,ho,hd⟩ := label_close hx hy hr hsmall (by simp [x,insert_start])
    (by simp [y,insert_start]) (compress G hx hy rfl rfl)
  refine ⟨_,H,fun s hs => ho s (hb.le.trans hs),fun s => (hd s).trans_lt hb,?_,?_⟩
  · intro s hs
    exact ho s (le_trans (by linarith : 2*r ≤ s-400) (le_abs_self _))
  filter_upwards [eventually_gt_atTop A] with n hn
  have hk := knot hx y hr (n-A)
  simpa only [x,y,insert_start,if_neg (by omega : n-A ≠ 0),Nat.sub_add_cancel hn.le] using hk

theorem Align.costs (H : Align t ε h) (hf : Admissible f) (hs : bestPass f = 400) :
    ∀ᶠ n : ℕ in atTop, L (h ∘ f) (depths t n) = L f (slack n) := by
  filter_upwards [H.knots] with n hn
  rw [L,L,H.floor hf hs,hs,← hn]
  simp_rw [H.distance f]

theorem Grid.intervals (G : Grid t) {P : ℝ → Prop}
    (h : ∀ᶠ n : ℕ in atTop, ∀ δ ∈ Icc (depths t (n+1)) (depths t n), P δ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), P δ := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨depths t k,Real.exp_pos _,?_⟩
  rintro δ ⟨hd,hk'⟩
  have ht : Levels (fun n => 400-depths t n) := by
    refine ⟨fun _ _ h => sub_lt_sub_left (G.decreases h) _,
      fun _ => sub_lt_self _ (Real.exp_pos _),?_⟩
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(400:ℝ))).sub
      (tendsto_nhdsWithin_iff.mp G.falls).1
  have he : 400-depths t 0 ≤ 400-δ := sub_le_sub_left
    (hk'.le.trans (G.decreases.antitone (Nat.zero_le k))) _
  obtain ⟨n,ha,hb⟩ := ht.covers he (sub_lt_self _ hd)
  change 400-depths t n ≤ 400-δ at ha
  change 400-δ < 400-depths t (n+1) at hb
  have hn : k ≤ n := by
    by_contra! hh
    linarith [G.decreases.antitone (Nat.succ_le_of_lt hh)]
  exact hk n hn δ ⟨by linarith,by linarith⟩

end Collection
end Detours
