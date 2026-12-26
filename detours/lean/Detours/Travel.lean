import Detours.Itinerary

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

variable {R : ℝ → ℝ} {t : ℕ → ℝ} {ε : ℝ} {h : ℝ → ℝ} {f : Plane → ℝ}

def follows (f : Plane → ℝ) (R : ℝ → ℝ) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ),
    R δ / 8 ≤ L f δ ∧ L f δ ≤ 74*R δ ∧ (200 ≤ R δ → L f δ ≤ 8*R δ)

theorem all_depths (H : Target R) (G : Grid t) (hR : fine t (logs R))
    (hf : Admissible f)
    (h : ∀ᶠ n : ℕ in atTop, L f (depths t n) ∈
      Icc (101/100*R (depths t n)/8) (271 + 606/100*R (depths t n))) :
    follows f R := by
  apply G.intervals
  filter_upwards [h,(tendsto_add_atTop_nat 1).eventually h,
    H.factor hR (by norm_num : (1:ℝ) < 1001/1000)] with n hn hm hr
  intro δ hd
  have hp : 0 < depths t (n+1) := Real.exp_pos _
  have hq : 0 < δ := hp.trans_le hd.1
  have lo := monotone_length hf hq hd.2
  have hi := monotone_length hf hp hd.1
  have h₁ : R (depths t n) ≤ R δ := H.ordered hq (Real.exp_pos _) hd.2
  have h₂ : R δ ≤ R (depths t (n+1)) := H.ordered hp hq hd.1
  have ha := H.lower δ hq
  have hb := hn.1.trans lo
  have hc := hi.trans hm.2
  refine ⟨by linarith,by linarith,fun _ => by linarith⟩

theorem Align.local_change (S : Align t ε h) {η : ℝ} (he : 0 < η) :
    ∃ k, ∀ N : Plan, Agree k N (fun _ => 0) →
    Local η (h ∘ mountain N) (h ∘ Last.hill 0) := by
  obtain ⟨δ,hd,hs⟩ := Metric.continuousAt_iff.mp
    (S.smooth.continuous.continuousAt (x:=400)) (η/2) (by positivity)
  obtain ⟨k,hk⟩ := local_prefix (lt_min he hd)
  refine ⟨k,fun N hN p hp => ?_⟩
  have hl := hk hN
  rw [zero_design] at hl
  obtain ⟨hx,ha,hb⟩ := hl p (fun eq => hp (congrArg h eq))
  have hb' (s : ℝ) (h' : |s-400| < min η δ / 2) : |h s-400| < η/2 := by
    have hh := hs (show dist s 400 < δ by
      rw [Real.dist_eq];linarith [min_le_right η δ])
    rwa [Real.dist_eq,S.pass] at hh
  exact ⟨⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩,hb' _ ha,hb' _ hb⟩

theorem Target.travel (H : Target R) (G : Grid t) (hR : fine t (logs R))
    (S : Align t ε h) {η : ℝ} (he : 0 < η) :
    ∃ w, Ridge.Works w ∧ Local η (h ∘ Ridge.land w) (h ∘ Last.hill 0) ∧
      follows (h ∘ Ridge.land w) R ∧
      (Tendsto R (𝓝[>] 0) atTop → 400 ∉ floors (h ∘ Ridge.land w)) := by
  obtain ⟨k,hk⟩ := S.local_change he
  obtain ⟨N,hw,hN,ho,ha⟩ := H.at_marks G hR k
  have hf := Ridge.valid_land hw
  refine ⟨line N,hw,hk _ hN,all_depths H G hR (S.terrain hf) ?_,?_⟩
  · filter_upwards [S.costs hf (Ridge.summit_pass hw),ha] with n hn he
    rw [hn]
    exact he
  intro hr hx
  have hb := S.walk (mountain N) 400
  rw [S.pass] at hb
  have hh := ((ho hr).2.2.2.1 400).mp (hb.mp hx)
  norm_num at hh

theorem Target.of_hill (hf : Admissible f) (hc : ContinuousOn (L f) (Ioi 0)) :
    Target (L f) :=
  ⟨hc,fun _ hx _ _ h => monotone_length hf hx h,fun _ hd => basic hf hd,subpower hf⟩

end Collection
end Detours
