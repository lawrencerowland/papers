import Detours.Gradients

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

open Water.Last Ridge
variable {B : ℝ → ℝ}

def alternative (B : ℝ → ℝ) (g : Plane → ℝ) :=
  Admissible g ∧ bestPass g = 400 ∧ same g (Last.hill 0) ∧
  ContinuousOn (L g) (Ioi 0) ∧ link g 400 ∧ 400 ∉ floors g ∧
  Tendsto (L g) (𝓝[>] 0) atTop ∧ Tendsto (fun δ => L g δ / B δ) (𝓝[>] 0) (𝓝 0)

theorem later_work (hB : Tendsto B (𝓝[>] 0) atTop) (k : ℕ) :
    alternative B (later (steps B) k) := by
  have hm := late_mono (room_mono B) k
  have hs := late_slow (few_steps B) k
  have hw := built (absorb hs)
  have ho := fixed_outcome hw (oscillating (late_many (many_steps hB) k))
  have hn : 400 ∉ floors (later (steps B) k) := by
    intro hx
    have h := (ho.2.2.2.1 400).mp hx
    norm_num at h
  have hp := summit_pass hw
  have hg := valid_land hw
  refine ⟨hg,hp,reference hw,continuous_length hg hp (land_rises hw),ho.2.1,hn,
    no_route_rise hg hp hn,gradual hB hg ?_⟩
  filter_upwards [eventually_ge_atTop 33] with n hn'
  have hu := (sandwich (absorb hs) (by omega : 32 ≤ n)).2
  rw [budget hm (by norm_num) hn'] at hu
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num)))

/-- One sequence handles all accuracies, all finite derivative orders,
and each individual column, without changing its common record. -/
theorem smooth_limit (B : ℝ → ℝ) (hB : Tendsto B (𝓝[>] 0) atTop) :
    Admissible (Last.hill 0) ∧ bestPass (Last.hill 0) = 400 ∧
    ContinuousOn (L (Last.hill 0)) (Ioi 0) ∧ crosses (Last.hill 0) 400 265 ∧
    ∃ G : ℕ → Plane → ℝ, (∀ k, alternative B (G k)) ∧
      (∀ m : ℕ, ∀ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop, closeThrough m ε (G k) (Last.hill 0)) ∧
      (∀ x : ℝ, ∀ᶠ k : ℕ in atTop, ∀ y : ℝ, G k (x,y) = Last.hill 0 (x,y) ∧
        ∀ j : ℕ, iteratedFDeriv ℝ j (G k) (x,y) = iteratedFDeriv ℝ j (Last.hill 0) (x,y)) ∧
      (∀ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop, (∀ p, |G k p-Last.hill 0 p| < ε) ∧
        (∀ a, ε ≤ |a-400| → Water.Detour.dry (G k) a = Water.Detour.dry (Last.hill 0) a) ∧
        (∀ δ ≥ ε, L (G k) δ = L (Last.hill 0) δ)) := by
  have hm := room_mono B
  have hs := few_steps B
  exact ⟨(Last.outcome 0).1,(Last.outcome 0).2.2.1,easy_regular,short_reference,
    later (steps B),later_work hB,fun m _ he => eventually_close hm hs m he,
    eventually_equal hm hs,fun _ he => eventually_agrees hm hs he⟩

theorem finite_survey (B : ℝ → ℝ) (hB : Tendsto B (𝓝[>] 0) atTop)
    (P : Finset Plane) (A : Finset ℝ) (hA : 400 ∉ A) (m : ℕ) (ε : ℝ) (he : 0 < ε) :
    Admissible (Last.hill 0) ∧ bestPass (Last.hill 0) = 400 ∧
    ContinuousOn (L (Last.hill 0)) (Ioi 0) ∧ crosses (Last.hill 0) 400 265 ∧
    ∃ g, Admissible g ∧ bestPass g = 400 ∧ same g (Last.hill 0) ∧
      ContinuousOn (L g) (Ioi 0) ∧ Last.link g 400 ∧ 400 ∉ floors g ∧
      (∀ p, |g p-Last.hill 0 p| < ε) ∧ (∀ p ∈ P, g p = Last.hill 0 p) ∧
      (∀ p ∈ P, ∀ y, g (p.1,y) = Last.hill 0 (p.1,y)) ∧
      (∀ p ∈ P, ∀ y, ∀ j : ℕ, iteratedFDeriv ℝ j g (p.1,y) =
        iteratedFDeriv ℝ j (Last.hill 0) (p.1,y)) ∧
      (∀ j ≤ m, ∀ p ∈ frame, ‖iteratedFDeriv ℝ j g p - iteratedFDeriv ℝ j (Last.hill 0) p‖ < ε) ∧
      (∀ a : ℝ, ε ≤ |a-400| → Water.Detour.dry g a = Water.Detour.dry (Last.hill 0) a) ∧
      (∀ a ∈ A, Water.Detour.dry g a = Water.Detour.dry (Last.hill 0) a) ∧
      (∀ δ ≥ ε, L g δ = L (Last.hill 0) δ) ∧
      Tendsto (L g) (𝓝[>] 0) atTop ∧ Tendsto (fun δ => L g δ / B δ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hf,hf',hc,hd,G,hg,hclose,hcols,hagree⟩ := smooth_limit B hB
  obtain ⟨η,hη,_,ha⟩ := finite_tolerance P A hA he
  have hP : ∀ᶠ k : ℕ in atTop, ∀ p ∈ P, ∀ y : ℝ, G k (p.1,y) = Last.hill 0 (p.1,y) ∧
      ∀ j : ℕ, iteratedFDeriv ℝ j (G k) (p.1,y) = iteratedFDeriv ℝ j (Last.hill 0) (p.1,y) :=
    (eventually_all_finset _).2 (fun p _ => hcols p.1)
  obtain ⟨k,hk,hk',h₁,h₂,h₃⟩ := (hP.and ((hclose m ε he).and (hagree η hη.1))).exists
  obtain ⟨hg₁,hg₂,hg₃,hg₄,hg₅,hg₆,hg₇,hg₈⟩ := hg k
  exact ⟨hf,hf',hc,hd,G k,hg₁,hg₂,hg₃,hg₄,hg₅,hg₆,fun p => (h₁ p).trans hη.2,
    fun p hp => (hk p hp p.2).1,fun p hp y => (hk p hp y).1,fun p hp y => (hk p hp y).2,
    hk',fun _ h => h₂ _ (hη.2.le.trans h),fun a h => h₂ a (ha a h),
    fun _ h => h₃ _ (hη.2.le.trans h),hg₇,hg₈⟩

end Collection
end Detours
