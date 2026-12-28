import Grooves.TiltLocal
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

namespace Tilt
open Route
variable (A : Tilt) (B : Pulse) {n i : ℕ} {x y t a b d e : ℝ} {p q u v : Plane} {N : Ruler}

theorem summit_case (hr : r2 x y < 1/16) (hm : IsLocalMax (A.mapH B) (x,y)) :
    (x,y) = P ∨ (x,y) = Q := by
  rcases lt_or_eq_of_le (rho_nonneg (probe (x,y))) with h|h
  · let u := probe (x,y)
    have he : rho u < 1/4 := by
      have hl : rho u^2 = r2 x y := rho2 (x,y)
      nlinarith
    have hh : IsLocalMax (A.mapH B ∘ invProbe x) u := by
      apply IsLocalMax.comp_continuous _ (invProbe_cont x).continuousAt
      rwa [show invProbe x u = (x,y) from invert_probe _ _]
    have hl : A.mapH B ∘ invProbe x =ᶠ[𝓝 u] A.localH B := by
      filter_upwards [rho_cont.continuousAt.eventually (gt_mem_nhds he)] with v hv
      exact A.local_eq B x hv
    have hm' := hh.congr hl
    have hn := A.no_ray_max B (dir_unit h) h
    rw [dir_restore h] at hn
    exact (hn hm').elim
  have he := rho_zero h.symm
  have hu : x^2-1 = 0 := congrArg Prod.fst he
  have hv : y-axis x = 0 := congrArg Prod.snd he
  rw [axis_id (by linarith : x^2 ≤ 1.25)] at hv
  rcases eq_or_eq_neg_of_sq_eq_sq x 1 (by linarith) with hx|hx
  · exact Or.inr (Prod.ext hx (by change y = 1;linarith))
  exact Or.inl (Prod.ext hx (by change y = -1;linarith))

theorem peak_only (hz : (x,y) ∈ frame) (hm : IsLocalMaxOn (A.mapH B) frame (x,y)) :
    (x,y) = P ∨ (x,y) = Q := by
  have hi := A.interior B hz hm
  have h : IsLocalMax (A.mapH B) (x,y) :=
    hm.isLocalMax (mem_of_superset (inner_open.mem_nhds hi) inner_sub)
  by_cases hr : r2 x y < 1/16
  · exact A.summit_case B hr h
  have eh : ∀ᶠ p : Plane in 𝓝 (x,y), A.mapH B p = back p := by
    have hl : ∀ᶠ p : Plane in 𝓝 (x,y), 1/32 < r2 p.1 p.2 :=
      r2_smooth.continuous.continuousAt.eventually
        (lt_mem_nhds (show 1/32 < r2 x y by linarith))
    filter_upwards [hl] with p hp
    rcases p with ⟨u,v⟩
    simp only [mapH,A.cut_off B hp.le,sub_zero,back]
  have hb : IsLocalMax back (x,y) := by
    have eq := eh.self_of_nhds
    filter_upwards [h,eh] with p ht he
    rwa [← he,← eq]
  have hy := on_ridge hi (show IsLocalMaxOn back frame (x,y) from
    (show ∀ᶠ p in 𝓝 (x,y), back p ≤ back (x,y) from hb).filter_mono nhdsWithin_le_nhds)
  subst y
  have hm' : IsLocalMax ridge x := by
    have ht : Tendsto (fun t : ℝ => (t,axis t)) (𝓝 x) (𝓝 (x,axis x)) :=
      (continuous_id.prodMk axis_smooth.continuous).continuousAt
    filter_upwards [ht.eventually hb] with v hv
    rwa [ridge_form,ridge_form] at hv
  have he := axis_peak hi.1 hm'
  rcases le_total x 0 with h'|h'
  · left
    rw [abs_of_nonpos h'] at he
    have hh : x = -1 := by linarith
    rw [hh,axis_id (by norm_num)]
  right
  rw [abs_of_nonneg h'] at he
  rw [he,axis_id (by norm_num)]

theorem admissible : Admissible (A.mapH B) where
  smooth := A.map_smooth B
  rim _ hp he := A.rim B hp he
  pos _ hp := A.pos B hp
  left := A.left B
  right := A.right B
  maxima := by
    rintro ⟨x,y⟩ hp
    refine ⟨A.peak_only B hp,?_⟩
    intro he
    have hh : A.mapH B (x,y) = 800 := by
      rcases he with he|he
      · rw [he];exact A.left B
      rw [he];exact A.right B
    apply IsMaxOn.localize
    intro p h
    exact (A.ceiling B h).trans_eq hh.symm

end Tilt

end Sharp
end Grooves
