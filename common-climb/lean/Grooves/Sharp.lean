import Grooves.Core

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

variable {f g : Plane → ℝ} {γ : ℝ → Plane} {w : ℝ → ℝ} {a b L η δ : ℝ}
    {N : Ruler}

theorem half (he : 0 < η) (C : Core f g L η) (J : Link f g η C.s C.R)
    (hg : Continuous γ) (hab : a ≤ b) (hbox : ∀ t, γ t ∈ frame)
    (hw : Charge (f ∘ γ) (g ∘ γ) w a b)
    (ha : γ a = P) (hb : (γ b).1 = 0) :
    L-11*η ≤ w b-w a := by
  have hstart : C.s (γ a) ≤ C.R := by rw [ha,C.start];exact C.last.1.trans C.last.2
  have hend : C.R ≤ C.s (γ b) := C.Rlt.le.trans (C.separator _ hb)
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc hab (C.cont.comp hg).continuousOn
    (show C.R ∈ Icc (C.s (γ a)) (C.s (γ b)) from ⟨hstart,hend⟩)
  have hcap := C.cross hg ht.1 (hw.restrict le_rfl ht.2) ha et
  rw [C.radius] at hcap
  have ht' := crossing he J hg ht.2 hbox (hw.restrict ht.1 le_rfl) et hb (C.at_R _ et)
  linarith

theorem lower (he : 0 < η) (hm : Matched f (turn f)) (C : Core f (turn f) L η)
    (J : Link f (turn f) η C.s C.R) (N : Ruler) :
    L-11*η ≤ price N f (turn f) := by
  apply cost_at_least hm
  intro B d walk
  obtain ⟨T,hT⟩ := (shared_iff (pair_ok hm)).mpr walk
  obtain ⟨w,hw,hb⟩ := payment hm.2.1 hm.2.2.1 (hT _ (Or.inl rfl)) (hT _ (Or.inr rfl))
  obtain ⟨c,hc,ec⟩ := cross_middle T
  have h₁ := half he C J (Route.Gate.continuous_journey T) hc.1 T.inside
    (hw.restrict le_rfl hc.2) T.start ec
  let U := Landscape.reverse T
  have hw' : Charge (f ∘ U.go) (turn f ∘ U.go) (fun t => -w (d-t)) 0 d := by
    simpa only [U,reverse,Function.comp_def,turn,neg_neg,sub_zero] using hw.rev
  have eu : (U.go (d-c)).1 = 0 := by
    simp only [U,reverse,sub_sub_cancel,Prod.fst_neg,ec,neg_zero]
  have h₂ := half he C J (Route.Gate.continuous_journey U) (sub_nonneg.mpr hc.2)
    U.inside (hw'.restrict le_rfl (sub_le_self _ hc.1)) U.start eu
  simp only [sub_zero,sub_sub_cancel] at h₂
  linarith

/-- A realisation hypothesis for the analytic part of the sharpness argument.
    These are pointwise and single-terrain conditions. There is no assumed
    lower bound for routes and no assumed comparison with a common optimum. -/
def Realised (L δ : ℝ) : Prop :=
  ∀ η, 0 < η → η < 1/100 → 8*η < L-800 →
  ∃ f : Plane → ℝ, Matched f (turn f) ∧ SlopeCap f L ∧ SlopeCap (turn f) L ∧
    (∀ p, |f p-turn f p| ≤ δ) ∧
    ∃ C : Core f (turn f) L η, Nonempty (Link f (turn f) η C.s C.R)

/-- Conditional sharpness. The geometric realisation is a separate obligation. -/
theorem sharp (hL : 800 < L) (h : Realised L δ) (N : Ruler) : IsLUB (prices N L δ) L := by
  apply ceiling_iff.mpr
  intro ε he
  let η := min (ε/12) (min (1/200) ((L-800)/16))
  have hp : 0 < η := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have hu : η < 1/100 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  obtain ⟨f,hm,hf,hg,hd,C,⟨J⟩⟩ := h η hp hu (by
    linarith [show η ≤ (L-800)/16 from (min_le_right _ _).trans (min_le_right _ _)])
  refine ⟨f,turn f,hm,hf,hg,hd,?_⟩
  linarith [lower hp hm C J N,show η ≤ ε/12 from min_le_left _ _]

theorem necessary (hf : Admissible f) (hc : SlopeCap f L) : 800 < L := by
  obtain ⟨b,hb,w,h,hu⟩ := saving hf hc
  obtain ⟨h₁,h₂⟩ := first_endpoints hf
  have hh := (hu 0 1 le_rfl zero_le_one le_rfl).2
  simp only [Function.comp_apply,h₁,h₂] at hh
  linarith

end Sharp
end Grooves
