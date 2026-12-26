import Detours.Slower

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

variable {f g : Plane → ℝ} {s ε : ℝ} {p : Plane}

def closeThrough (m : ℕ) (ε : ℝ) (g f : Plane → ℝ) :=
  ∀ j ≤ m, ∀ p ∈ frame, ‖iteratedFDeriv ℝ j g p - iteratedFDeriv ℝ j f p‖ < ε

theorem left_join (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (h : ∀ q : Plane, q.1 < s → g q = f q) (hp : p.1 ≤ s) (j : ℕ) :
    iteratedFDeriv ℝ j g p = iteratedFDeriv ℝ j f p := by
  let r : ℝ → Plane := fun x => (x,p.2)
  have hr : Tendsto r (𝓝[<] p.1) (𝓝 p) :=
    (show Continuous r by unfold r;fun_prop).continuousWithinAt
  have H : Continuous (iteratedFDeriv ℝ j g) := hg.continuous_iteratedFDeriv (mod_cast le_top)
  have F : Continuous (iteratedFDeriv ℝ j f) := hf.continuous_iteratedFDeriv (mod_cast le_top)
  apply tendsto_nhds_unique_of_eventuallyEq ((H.tendsto p).comp hr) ((F.tendsto p).comp hr)
  filter_upwards [show ∀ᶠ x : ℝ in 𝓝[<] p.1, x < p.1 from self_mem_nhdsWithin] with x hx
  have he : g =ᶠ[𝓝 (r x)] f := by
    filter_upwards [continuous_fst.continuousAt.eventually
      (eventually_lt_nhds (show (r x).1 < s from hx.trans_le hp))] with q hq
    exact h q hq
  exact (he.iteratedFDeriv ℝ j).eq_of_nhds

theorem right_join (h : ∀ q : Plane, s < q.1 → g q = f q) (hp : s < p.1) (j : ℕ) :
    iteratedFDeriv ℝ j g p = iteratedFDeriv ℝ j f p := by
  have he : g =ᶠ[𝓝 p] f := by
    filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds hp)] with q hq
    exact h q hq
  exact (he.iteratedFDeriv ℝ j).eq_of_nhds

theorem thin_strip (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (h : ∀ q : Plane, q.1 < 0 → g q = f q)
    (he : 0 < ε) (m : ℕ) :
    ∃ a > (0:ℝ), ∀ j ≤ m, ∀ p ∈ frame, p.1 ≤ a →
      ‖iteratedFDeriv ℝ j g p - iteratedFDeriv ℝ j f p‖ < ε := by
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.range (m+1), ∀ p ∈ frame, p.1 ≤ a →
      ‖iteratedFDeriv ℝ j g p - iteratedFDeriv ℝ j f p‖ < ε := by
    rw [eventually_all_finset]
    intro j _
    let D := iteratedFDeriv ℝ j g - iteratedFDeriv ℝ j f
    have hd : Continuous D :=
      (hg.continuous_iteratedFDeriv (mod_cast le_top)).sub
        (hf.continuous_iteratedFDeriv (mod_cast le_top))
    obtain ⟨b,hb,hu⟩ := Metric.uniformContinuousOn_iff.mp
      (frame_compact.uniformContinuousOn_of_continuous hd.continuousOn) ε he
    filter_upwards [Ioo_mem_nhdsGT hb] with a h₀
    intro p hp hx
    rcases le_or_gt p.1 0 with hl|hl
    · rwa [left_join hg hf h hl j,sub_self,norm_zero]
    let q : Plane := (0,p.2)
    have hq : q ∈ frame := ⟨⟨by norm_num [q],hp.1.2⟩,⟨by norm_num [q],hp.2.2⟩⟩
    have heq : D q = 0 := sub_eq_zero.mpr (left_join hg hf h (p:=q) le_rfl j)
    have hs : dist p q < b := by
      simpa [q,Prod.dist_eq,Real.dist_eq,abs_of_pos hl,hl.le] using hx.trans_lt h₀.2
    have hh := hu p hp q hq hs
    rw [heq,dist_zero_right] at hh
    exact hh
  obtain ⟨a,hp,hb⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and ha).exists
  exact ⟨a,hp,fun j hj => hb j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩

end Collection
end Detours
