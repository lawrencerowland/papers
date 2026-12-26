import Detours.DipEnds
import Detours.DipClosest

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {s t r d δ x y : ℝ} {N M : Plan}

/-- A visit in the shared short section can be projected toward the
    middle. Below that section the whole narrow interval is dry. -/
theorem channel (T : Trip (dry (hills N) (400-δ)) P Q d)
    (he : Agree 2049 N M) (hd : 0 ≤ δ) (h : δ < slackY)
    (hst : s ≤ t) (hs : Y (T.go s) ≤ edgeY) (ht : Y (T.go t) = 1/128)
    (hc : |x| ≤ margin) (hz : ∀ u ∈ Icc s t, x ∈ uIcc 0 (T.go u).2)
    (hy : y ∈ Icc (0:ℝ) (1/128)) :
    (y,x) ∈ dry (hills M) (400-δ) := by
  rcases le_or_gt y edgeY with ha|ha
  · have hm := hc.trans (show margin ≤ 1 by norm_num [margin])
    refine ⟨in_square ⟨by linarith [hy.1],by linarith [hy.2]⟩
      ⟨by linarith [(abs_le.mp hm).1],by linarith [(abs_le.mp hm).2]⟩,?_⟩
    exact (sub_le_self _ hd).trans (tunnel M ⟨hy.1,ha⟩ hc)
  obtain ⟨u,hu,he'⟩ := intermediate_value_Icc hst (Y_cont.comp T.lipschitz.continuous).continuousOn
    (show y ∈ Icc ((Y ∘ T.go) s) ((Y ∘ T.go) t) from
      ⟨hs.trans ha.le,hy.2.trans_eq ht.symm⟩)
  have hl : δ < 400*S (y/2) := h.trans_le (mul_le_mul_of_nonneg_left
    (smoothTransition.monotone (by linarith)) (by norm_num))
  obtain ⟨hy',hx,_⟩ := local_gate (T.inside u)
    ⟨(by norm_num [edgeY] : 0 < edgeY).trans ha,hy.2⟩ hl he'
  have hq : hills N (T.go u) = hills M (T.go u) :=
    by_contradiction fun hn => (differs he hn).2.1.not_ge (ha.le.trans_eq hy'.symm)
  have hh := (T.inside u).2.trans_eq hq
  rw [show T.go u = (y,(T.go u).2) from Prod.ext hy' rfl] at hh
  exact shrink_point ⟨hy,hx⟩ hh (sub_le_self _ hd) (hz _ hu)

theorem vertical {K : Set Plane} (h : ∀ b ∈ Icc s t, (b,x) ∈ K) (hst : s ≤ t) :
    Nonempty (Trip K (s,x) (t,x) (t-s)) := by
  have ht := Water.Detour.clock (γ := fun b => (b,x)) (v := id) hst h continuousOn_id (by
    intro u _ v _ huv
    simp only [span,sub_self,abs_zero,add_zero,id_eq,abs_of_nonpos (sub_nonpos.mpr huv)]
    linarith)
  exact ht

theorem along_end {a : ℝ} {p : Plane} (hp : shaft p.1 p.2)
    (ha : a ≤ 400) (he : p ∈ dry (hills M) a) (hz : x ∈ uIcc 0 p.2) :
    Nonempty (Trip (dry (hills M) a) p (p.1,x) |p.2-x|) ∧
    Nonempty (Trip (dry (hills M) a) (p.1,x) p |x-p.2|) := by
  have hh (b) (hb : b ∈ uIcc p.2 x) : (p.1,b) ∈ dry (hills M) a :=
    shrink_point hp he.2 ha (ordConnected_uIcc.uIcc_subset right_mem_uIcc hz hb)
  exact ⟨Water.Detour.straight hh rfl,
    Water.Detour.straight (fun b hb => hh b (by rwa [uIcc_comm] at hb)) rfl⟩

theorem ruler {K : Set Plane} (T : Trip K P Q d) (hr : r ∈ Icc s t) :
    |(T.go s).2-(T.go r).2| + ((T.go t).1-(T.go s).1) +
      |(T.go r).2-(T.go t).2| ≤ t-s := by
  have h1 := T.speed s r hr.1
  have h2 := T.speed r t hr.2
  unfold span at h1 h2
  linarith [neg_le_abs ((T.go s).1-(T.go r).1),neg_le_abs ((T.go r).1-(T.go t).1)]

end Descent
end Detours
