import Climb.Conceal
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

variable {l w ε : ℝ} {φ : ℝ → ℝ}

open Climb.Ring

def menu (N : Ruler) (f g : Plane → ℝ) (ε : ℝ) :=
  fitsR N f 8.2 412 ∧ (∀ d, fitsR N g d (412+ε) → 0.05/ε ≤ d) ∧
  fitsR N g (0.12/ε) 400 ∧ fitsR N g 4 (412+1.25*ε)

theorem menu_for (hε : ε ∈ Ioc (0:ℝ) 0.001) (he : Ring.Small (ε/40)) (n : ℕ)
    (hk : scaled (ε/40) (n+1)) (hn : 0.05/ε ≤ 1.4*(n:ℝ)) (N : Ruler) :
    menu N (land (n+1) (ε/40) false) (land (n+1) (ε/40) true) ε := by
  refine ⟨from_coord N (short_walk he (n+1)),?_,?_,?_⟩
  · intro d hd
    exact hn.trans (long_road he n hd (by linarith [hε.1]))
  · apply wait_until (from_coord N (common_walk (n+1) he true)) _ le_rfl
    apply (length_bound (n+1)).trans
    unfold scaled at hk
    exact (le_div_iff₀ hε.1).mpr (by linarith)
  apply wait_until (quick_walk N he (n+1) true)
  · unfold quick
    linarith [N.diag_range.2]
  linarith

def witness (f g : Plane → ℝ) (ε : ℝ) :=
  agreementAll f g ∧ (∀ p, |f p-g p| ≤ 2.5*ε) ∧
    ∀ N, menu N f g ε ∧
      ∀ φ : ℝ → ℝ, Continuous φ → Monotone φ → controlled ε φ → matching N f g φ

theorem construct (hε : ε ∈ Ioc (0:ℝ) 0.001) : ∃ f g, witness f g ε := by
  obtain ⟨n,hn,hl⟩ := select hε
  have he : Ring.Small (ε/40) := ⟨by linarith [hε.1],by linarith [hε.2]⟩
  have h₁ : Narrow (ε/40) (n+1) := by unfold Narrow;unfold scaled at hn; linarith
  refine ⟨_,_,⟨all_equal he h₁,fun N => every N he hn false true⟩,fun p => ?_,?_⟩
  · linarith [small_change he (n+1) false true p]
  intro N
  exact ⟨menu_for hε he n hn hl N,fun φ hc hm hp =>
    blind_agree N he (limited hε.1 he hn hp) hc hm false true⟩

theorem witness.gap (h : witness f g ε) (N : Ruler) (hb : b ∈ Icc 412 (412+ε)) :
    ∃ d e, shortestR N f b d ∧ shortestR N g b e ∧ d ≤ 8.2 ∧ 0.05/ε ≤ e := by
  obtain ⟨hA,hB,hC,_⟩ := (h.2.2 N).1
  have ha := wait_until hA le_rfl hb.1
  have hc := wait_until hC le_rfl (show 400 ≤ b by linarith [hb.1])
  obtain ⟨d,hd⟩ := attained h.1.1.1.1.smooth.continuous ha
  obtain ⟨e,he⟩ := attained h.1.1.1.2.1.smooth.continuous hc
  exact ⟨d,e,hd,he,hd.2 _ ha,hB e (wait_until he.1 le_rfl hb.2)⟩

theorem witness.waivers (h : witness f g ε) (N : Ruler) (w : ℝ)
    (hl : l ∈ Icc (0:ℝ) (0.01/ε)) : matching N f g (excess w l) :=
  (h.2.2 N).2 _ (fee_cont _ _) (fee_mono w hl.1) (waiver w hl)

end Climb.Map
