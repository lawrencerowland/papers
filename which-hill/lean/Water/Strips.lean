import Water.Pocket

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.LocalView
open Paired Paired.Sard

open Last SixCases
open Thread (finiteAt)
open Together (both)

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! At a sampled first coordinate compare the whole line, even all
transverse derivatives. In particular the join itself can be sampled. -/
def transect (f g : Plane → ℝ) (x : ℝ) : Prop :=
  ∀ y, f (x,y) = g (x,y) ∧
    ∀ n, iteratedFDeriv ℝ n f (x,y) = iteratedFDeriv ℝ n g (x,y)

theorem no_bend (u v y : ℝ) (hx : x ≤ 0) :
    Last.hill u (x,y) = Last.hill v (x,y) := by
  by_contra hh
  have ht := (Last.limited (p := ⟨x,y⟩) (u := u) (v := v) hh).2
  change raw u (y,x) ≠ raw v (y,x) at ht
  rw [left_side _ _ hx,left_side _ _ hx] at ht
  exact ht rfl

theorem over (u v y : ℝ) (hx : x ≤ 0) :
    landscape u (x,y) = landscape v (x,y) := by
  obtain ⟨A,ha⟩ := model u
  obtain ⟨B,hb⟩ := model v
  rw [ha,hb,A.fibre,B.fibre]
  exact no_bend _ _ _ hx

variable {f g : Plane → ℝ}

theorem left_lines (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ p : Plane, p.1 ≤ 0 → f p = g p) (hx : x ≤ 0) : transect f g x := by
  intro y
  refine ⟨h _ hx,fun n => ?_⟩
  let J (w : Plane → ℝ) (s : ℝ) := iteratedFDeriv ℝ n w (s,y)
  have hc (w : Plane → ℝ) (hw : ContDiff ℝ ∞ w) : Continuous (J w) :=
    (hw.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).comp
      (continuous_id.prodMk continuous_const)
  have he : EqOn (J f) (J g) (Iio (0:ℝ)) := by
    intro s hs
    have hk : f =ᶠ[𝓝 (s,y)] g := by
      filter_upwards [continuous_fst.continuousAt (gt_mem_nhds hs)] with p hp
      exact h _ (le_of_lt hp)
    exact (hk.iteratedFDeriv ℝ n).eq_of_nhds
  exact he.closure (hc _ hf) (hc _ hg) (show x ∈ closure (Iio (0:ℝ)) by
    rw [closure_Iio];exact hx)

theorem constant_slice (G : ℝ → Plane → ℝ) (u : ℝ)
    (hg : ContDiff ℝ ∞ (fun p : ℝ × Plane => G p.1 p.2)) : ContDiff ℝ ∞ (G u) := by
  have h : ContDiff ℝ ∞ (fun p : Plane => (u,p)) := contDiff_const.prodMk contDiff_id
  exact hg.comp h

theorem left_view (r u : ℝ) (hx : x ≤ 0) :
    transect (narrow r u) (landscape 99) x := by
  refine left_lines (constant_slice _ u (smooth r))
    (peaks 99).1.smooth (fun p hp => ?_) hx
  exact over (tune r u p.1) 99 p.2 hp

theorem right_view (hr : 0 < r) (u : ℝ) (hx : 2*r < x) :
    transect (narrow r u) (landscape 99) x := by
  intro y
  have hh : narrow r u =ᶠ[𝓝 (x,y)] landscape 99 := by
    filter_upwards [continuous_fst.continuousAt (lt_mem_nhds hx)] with p hp
    rw [narrow,away hr (le_of_lt hp)]
  exact ⟨hh.eq_of_nhds,fun n => (hh.iteratedFDeriv ℝ n).eq_of_nhds⟩

end Water.LocalView
