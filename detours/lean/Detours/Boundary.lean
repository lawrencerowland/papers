import Detours.Scarce

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {K M : Set Plane} {p o : Plane} {s d r u : ℝ} {f : Plane → ℝ}

/-- Cut at the first and last visits to the perimeter. -/
theorem trim (T : Trip K P Q d) (hr : 0 < r)
    (hp : r < dist P p) (hq : r < dist Q p) (h : ∃ z ∈ Icc 0 d, T.go z = p) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ d ∧
      T.go a ∈ sphere p r ∧ T.go b ∈ sphere p r ∧
      (∀ z ∈ Icc 0 a, r ≤ dist (T.go z) p) ∧
      (∀ z ∈ Icc b d, r ≤ dist (T.go z) p) := by
  obtain ⟨x,y,hx,hy,hy',hx',_⟩ := cut T hr hp hq h
  let g (t : ℝ) := dist (T.go t) p
  have hg : Continuous g := T.lipschitz.continuous.dist continuous_const
  let S := Icc 0 d ∩ {z | g z = r}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hg continuous_const)
  have hn : S.Nonempty := ⟨x,⟨hx,hy.trans hy'⟩,hx'⟩
  obtain ⟨a,⟨ha,ha'⟩,hm⟩ := hc.exists_isMinOn hn continuousOn_id
  obtain ⟨b,⟨hb,hb'⟩,hM⟩ := hc.exists_isMaxOn hn continuousOn_id
  have h₀ : r ≤ g 0 := by unfold g;rw [T.start];exact hp.le
  have h₁ : r ≤ g d := by unfold g;rw [T.stop];exact hq.le
  refine ⟨a,b,ha.1,hm (show b ∈ S from ⟨hb,hb'⟩),hb.2,ha',hb',?_,?_⟩
  · intro z hz
    change r ≤ g z
    by_contra! h'
    obtain ⟨w,hw,he⟩ := intermediate_value_Icc' hz.1 hg.continuousOn
      (show r ∈ Icc (g z) (g 0) from ⟨h'.le,h₀⟩)
    have hle : a ≤ w := hm (show w ∈ S from ⟨⟨hw.1,hw.2.trans (hz.2.trans ha.2)⟩,he⟩)
    exact h'.ne ((congrArg g (le_antisymm (hz.2.trans hle) hw.2)).trans he)
  intro z hz
  change r ≤ g z
  by_contra! h'
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc hz.2 hg.continuousOn
    (show r ∈ Icc (g z) (g d) from ⟨h'.le,h₁⟩)
  have hle : w ≤ b := hM (show w ∈ S from ⟨⟨hb.1.trans (hz.1.trans hw.1),hw.2⟩,he⟩)
  exact h'.ne ((congrArg g (le_antisymm hw.1 (hle.trans hz.1))).trans he)

/-- A point of the previous walk on this perimeter is high enough to
put the entire perimeter walk above the band. -/
theorem clear_band (hf : Admissible f) (hx : s ≤ f p) {q : Plane}
    (T : Trip (sphere o r) p q d) (hh : ∀ x ∈ sphere o r, f x ∉ Icc s (s+u^2))
    (t : ℝ) : s+u^2 < f (T.go t) := by
  apply high (s:=s+u^2) hf _ T _ t
  · have h₀ := hh _ (T.inside 0)
    rw [T.start] at h₀
    exact (lt_of_not_ge (fun h => h₀ ⟨hx,h⟩)).le
  intro x hx' he
  exact hh x hx' (he.symm ▸ right_mem_Icc.mpr (le_add_of_nonneg_right (sq_nonneg u)))

theorem stretch (T : Trip K P Q d) (h : ∃ z ∈ Icc 0 d, T.go z = p)
    (hr : 0 < r) (hp : r < dist P p) (hq : r < dist Q p)
    (hs : ∀ z ∈ K, r ≤ dist z p → z ∈ M)
    (h' : ∀ x ∈ K, ∀ y ∈ K, x ∈ sphere p r → y ∈ sphere p r →
      Nonempty (Trip M x y (8*r))) :
    Nonempty (Trip M P Q (d+8*r)) := by
  obtain ⟨a,b,ha,hab,hb,hx,hy,h₁,h₂⟩ := trim T hr hp hq h
  have hm := h' _ (T.inside a) _ (T.inside b) hx hy
  have H₁ := restrict_to (J:=M) T ha (fun z hz => hs _ (T.inside z) (h₁ z hz))
  have H₂ := restrict_to (J:=M) T hb (fun z hz => hs _ (T.inside z) (h₂ z hz))
  rw [T.start] at H₁
  rw [T.stop] at H₂
  exact Water.Detour.slow ((H₁.some.join hm.some).join H₂.some) (by linarith)

end Jump
end Detours
