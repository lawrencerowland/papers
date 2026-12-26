import Detours.OrdinaryLevels

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

open Water.Last Ridge
variable {R : ℝ → ℝ} {t : ℕ → ℝ} {η ε : ℝ} {h : ℝ → ℝ} {f : Plane → ℝ}

theorem short_reference : crosses (Last.hill 0) 400 265 := by
  have hp := (Last.outcome 0).2.2.1
  have hg : Slow (frequency (fun _ => 0)) := by
    intro k
    by_cases hk : k = 0
    · subst k
      exact Eventually.of_forall fun n => by rw [pow_zero,Real.one_le_exp_iff];positivity
    apply Eventually.of_forall
    intro n
    simp [frequency,zero_pow hk,(Real.exp_pos _).le]
  rw [← hp,budget_test (Last.outcome 0).1]
  intro n hn
  have he := (sandwich hg (by omega : 32 ≤ n)).2
  simpa [zero_design,Route.total] using he

theorem Align.base_trip (S : Align t ε h) :
    crosses (h ∘ Last.hill 0) 400 265 := by
  have hw := (S.distance _ 400 265).mpr short_reference
  rwa [S.pass] at hw

theorem final_trip (hf : Admissible f) (hs : bestPass f = 400) (hr : follows f R)
    (h : ¬Tendsto R (𝓝[>] 0) atTop) : ∃ D, crosses f 400 D := by
  rw [Filter.tendsto_atTop] at h
  obtain ⟨B,hB⟩ := not_forall.mp h
  have hF : ∃ᶠ d in 𝓝[>] (0:ℝ), R d < B := by simpa using (not_eventually.mp hB)
  refine ⟨74*B,close_floor hf.smooth.continuous ?_⟩
  intro δ hd
  obtain ⟨d,hd',hl,hr',hh⟩ := (hF.and_eventually (hr.and
    ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hd))))).exists
  have he := (attained hf (show 0 < d from hr')).1
  rw [hs] at he
  exact Water.Detour.longer (Water.Detour.lower he (sub_le_sub_left hh.le _))
    (by linarith [hl.2.1])

variable {w : ℝ → ℝ}

theorem Align.clean (S : Align t ε h) (hw : Works w) :
    ContinuousOn (L (h ∘ land w)) (Ioi 0) :=
  continuous_length (S.terrain (valid_land hw)) (S.floor (valid_land hw) (summit_pass hw))
    (S.respond (land_rises hw))

def Fits (reference g : Plane → ℝ) (R : ℝ → ℝ) (η : ℝ) :=
  Admissible g ∧ bestPass g = 400 ∧ same g reference ∧
  ContinuousOn (L g) (Ioi 0) ∧ link g 400 ∧
  Local η g reference ∧ (∀ p, |g p - reference p| < η) ∧
  (∀ a : ℝ, η ≤ |a-400| → Water.Detour.dry g a = Water.Detour.dry reference a) ∧
  (∀ δ ≥ η, L g δ = L reference δ) ∧ follows g R ∧
  (Tendsto R (𝓝[>] 0) atTop → 400 ∉ floors g) ∧
  (¬ Tendsto R (𝓝[>] 0) atTop → ∃ D, crosses g 400 D)

theorem Target.fit (H : Target R) (G : Grid t) (hR : fine t (logs R))
    (S : Align t ε h) (he : 0 < η) :
    ∃ g, Fits (h ∘ Last.hill 0) g R η := by
  obtain ⟨w,hw,hl,hf,ha⟩ := H.travel G hR S he
  have hg := S.terrain (valid_land hw)
  have hp := S.floor (valid_land hw) (summit_pass hw)
  have hq := S.floor (Last.outcome 0).1 (Last.outcome 0).2.2.1
  have hh := S.records hw (Ridge.constant 0)
  rw [show land (fun _ => 0) = Last.hill 0 from rfl] at hh
  exact ⟨h ∘ land w,hg,hp,hh,S.clean hw,S.connected hw,hl,hl.close he,
    fun _ => hl.water he,fun _ => hl.length hp hq he,hf,ha,final_trip hg hp hf⟩

end Collection
end Detours
