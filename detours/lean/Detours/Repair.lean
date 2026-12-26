import Detours.Perimeter

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {K J : Set Plane} {p : Plane} {d r u s t : ℝ} {f : Plane → ℝ}

theorem restrict_to (T : Trip K P Q d) (h : s ≤ t) (ha : ∀ z ∈ Icc s t, T.go z ∈ J) :
    Nonempty (Trip J (T.go s) (T.go t) (t-s)) :=
  clock (v:=id) h ha continuousOn_id (fun x _ y _ hxy => T.speed x y hxy)

theorem cut (T : Trip K P Q d) (hr : 0 < r)
    (hp : r < dist P p) (hq : r < dist Q p) (h : ∃ z ∈ Icc 0 d, T.go z = p) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ d ∧
      T.go a ∈ sphere p r ∧ T.go b ∈ sphere p r ∧
      (∀ z ∈ Icc 0 a, T.go z ≠ p) ∧ (∀ z ∈ Icc b d, T.go z ≠ p) := by
  let S := Icc 0 d ∩ {z | T.go z = p}
  have hc : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq T.lipschitz.continuous continuous_const)
  obtain ⟨z,hz,he⟩ := h
  have ne : S.Nonempty := ⟨z,hz,he⟩
  obtain ⟨l,⟨hl,hl'⟩,hm⟩ := hc.exists_isMinOn ne continuousOn_id
  obtain ⟨v,⟨hv,hv'⟩,hM⟩ := hc.exists_isMaxOn ne continuousOn_id
  have hx : l ≤ v := hm (show v ∈ S from ⟨hv,hv'⟩)
  have hg : Continuous (fun z => dist (T.go z) p) := T.lipschitz.continuous.dist continuous_const
  change T.go l = p at hl'
  change T.go v = p at hv'
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc' hl.1 hg.continuousOn
    (show r ∈ Icc (dist (T.go l) p) (dist (T.go 0) p) from by
      rw [hl',dist_self,T.start];exact ⟨hr.le,hp.le⟩)
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc hv.2 hg.continuousOn
    (show r ∈ Icc (dist (T.go v) p) (dist (T.go d) p) from by
      rw [hv',dist_self,T.stop];exact ⟨hr.le,hq.le⟩)
  change dist (T.go a) p = r at ha'
  change dist (T.go b) p = r at hb'
  refine ⟨a,b,ha.1,ha.2.trans (hx.trans hb.1),hb.2,ha',hb',?_,?_⟩
  · intro w hw hw'
    have hh : l ≤ w := hm (show w ∈ S from ⟨⟨hw.1,hw.2.trans (ha.2.trans hl.2)⟩,hw'⟩)
    have he : a = l := le_antisymm ha.2 (hh.trans hw.2)
    rw [he,hl',dist_self] at ha'
    exact hr.ne ha'
  intro w hw hw'
  have hh : w ≤ v := hM (show w ∈ S from ⟨⟨hv.1.trans (hb.1.trans hw.1),hw.2⟩,hw'⟩)
  have he : b = v := le_antisymm (hw.1.trans hh) hb.1
  rw [he,hv',dist_self] at hb'
  exact hr.ne hb'

theorem bypass (T : Trip K P Q d) (hr : 0 < r)
    (hp : r < dist P p) (hq : r < dist Q p) (hu : 8*r ≤ u)
    (h : ∀ x ∈ K, ∀ y ∈ K, x ∈ sphere p r → y ∈ sphere p r →
      Nonempty (Trip (K \ {p}) x y (8*r))) :
    Nonempty (Trip (K \ {p}) P Q (d+u)) := by
  by_cases he : ∃ z ∈ Icc 0 d, T.go z = p
  · obtain ⟨a,b,ha,hab,hb,hx,hy,h₁,h₂⟩ := cut T hr hp hq he
    have hm := h _ (T.inside a) _ (T.inside b) hx hy
    have H₁ := restrict_to (J:=K \ {p}) T ha (fun z hz => ⟨T.inside z,h₁ z hz⟩)
    have H₂ := restrict_to (J:=K \ {p}) T hb (fun z hz => ⟨T.inside z,h₂ z hz⟩)
    rw [T.start] at H₁
    rw [T.stop] at H₂
    exact Water.Detour.slow ((H₁.some.join hm.some).join H₂.some) (by linarith)
  push Not at he
  have ht := restrict_to (J:=K \ {p}) T T.nonneg (fun z hz => ⟨T.inside z,he z hz⟩)
  rw [T.start,T.stop,sub_zero] at ht
  exact Water.Detour.slow ht.some (by linarith)

end Jump
end Detours
