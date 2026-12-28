import Grooves.Rigidity
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

open Route
variable {N : Ruler} {b : ℝ}
variable {f g : Plane → ℝ}

theorem straight_exists (N : Ruler) : Nonempty (Journey N P Q (N.step P Q)) := by
  let γ (t : ℝ) : Plane := (-1+2*t,-1+2*t)
  have hi : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ frame := by
    intro t h
    rw [← square_eq]
    change -1+2*t ∈ strip ∧ -1+2*t ∈ strip
    constructor <;> constructor <;> linarith [h.1,h.2]
  have hs (s t : ℝ) : N.step (γ s) (γ t) ≤ (N.step P Q)*|s-t| := by
    change N.norm (-1+2*s-(-1+2*t)) (-1+2*s-(-1+2*t)) ≤ _
    rw [N.along,base_distance,show -1+2*s-(-1+2*t) = 2*(s-t) by ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact le_of_eq (by ring)
  obtain ⟨T,_⟩ := Landscape.fixed_segment (show 0 < (N.step P Q) by rw [base_distance];linarith [diag_positive N])
    hi hs (p:=P) (q:=Q) (by norm_num [γ,P]) (by norm_num [γ,Q])
  exact ⟨T⟩

theorem direct_budget (N : Ruler) (hf : Admissible f) : ∃ b, fitsR N f (N.step P Q) b := by
  obtain ⟨T⟩ := straight_exists N
  obtain ⟨K,hK,hl⟩ := has_cap hf
  let w t := (K*2*t-f (T.go t))/2
  refine ⟨w (N.step P Q)-w 0,T,w,le_rfl,?_⟩
  intro s t _ ht _
  have hh : euclidean.step (T.go s) (T.go t) ≤ 2*(t-s) :=
    (euclidean.step_le _ _).trans ((N.le_step _ _).trans
      (mul_le_mul_of_nonneg_left (T.speed _ _ ht) (by norm_num)))
  have hs := abs_le.mp ((hl _ (T.inside s) _ (T.inside t)).trans
    (mul_le_mul_of_nonneg_left hh hK))
  simp only [w,Function.comp_apply]
  constructor <;> linarith

theorem direct_shared (hn : ¬ Flat N) (hm : Matched f g) (hf : fitsR N f (N.step P Q) b) (M : Ruler) :
    price M f g ≤ b := by
  have hg := (hm.2.2.2.2.2.2.2.2.2.1 _ _ _).mp hf
  obtain ⟨T,hT⟩ := hf
  obtain ⟨U,w,hw,hU⟩ := hg
  rw [ruler_independent M N]
  apply csInf_le (bounded_below _ _ _)
  refine ⟨(N.step P Q),(shared_iff (pair_ok hm)).mp ⟨T,?_⟩⟩
  rintro v (rfl|h)
  · exact hT
  rw [mem_singleton_iff.mp h]
  refine ⟨w,hw,?_⟩
  intro s t ha hst hb
  have hx := hU s t ha hst hb
  simp only [Function.comp_apply] at hx ⊢
  rw [rigid hn T ⟨ha,hst.trans hb⟩,rigid hn T ⟨ha.trans hst,hb⟩]
  rwa [rigid hn U ⟨ha,hst.trans hb⟩,rigid hn U ⟨ha.trans hst,hb⟩] at hx

theorem fixed_record (hn : ¬ Flat N) (hf : Admissible f) :
    ∃ B : ℝ, ∀ u v, Matched u v →
      (∀ d b, fitsR N u d b ↔ fitsR N f d b) →
      ∀ M, price M u v ≤ B := by
  obtain ⟨b,hb⟩ := direct_budget N hf
  exact ⟨b,fun _ _ h he => direct_shared hn h ((he _ _).mpr hb)⟩

end Sharp
end Grooves
