import Detours.DipAnchors

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

variable {s t d δ : ℝ} {N M : Plan} (T : Trip (dry (hills N) (400-δ)) P Q d)

theorem approach (h : δ < slackY) (he : Agree 2049 N M) (hc : Continuous (hills M)) :
    ∃ s ∈ Icc (0:ℝ) d, T.go s ∈ boxY ∧
      ∀ z ∈ Icc (0:ℝ) s, T.go z ∈ dry (hills M) (400-δ) := by
  let F := Icc (0:ℝ) d ∩ T.go ⁻¹' boxY
  have hf : IsCompact F :=
    isCompact_Icc.inter_right (box_closed.preimage T.lipschitz.continuous)
  have hv : F.Nonempty := by
    obtain ⟨u,hu,hy⟩ := intermediate_value_Icc T.nonneg
      (Y_cont.comp T.lipschitz.continuous).continuousOn
      (show edgeY ∈ Icc ((Y ∘ T.go) 0) ((Y ∘ T.go) d) by
        simp only [Function.comp_apply,T.start,T.stop,Y_left,Y_right];norm_num [edgeY])
    obtain ⟨hy',hx,_⟩ := local_gate (T.inside u)
      (show edgeY ∈ Ioc (0:ℝ) (1/128) by norm_num [edgeY]) h hy
    exact ⟨u,hu,⟨(by norm_num [edgeY] : 0 ≤ edgeY).trans_eq hy'.symm,hy'.le⟩,hx⟩
  obtain ⟨s,⟨hs,hs'⟩,hl⟩ := hf.exists_isMinOn hv continuousOn_id
  have hp : 0 < s := hs.1.lt_of_ne (by
    intro hz
    change T.go s ∈ boxY at hs'
    rw [← hz,T.start] at hs'
    exact (by norm_num : ¬ (0:ℝ) ≤ -1) hs'.1.1)
  refine ⟨s,hs,hs',?_⟩
  have him : Ico (0:ℝ) s ⊆ {z | 400-δ ≤ hills M (T.go z)} := by
    intro z hz
    have hh : hills N (T.go z) = hills M (T.go z) := by
      by_contra hn
      exact hz.2.not_ge (hl (show z ∈ F from
        ⟨⟨hz.1,hz.2.le.trans hs.2⟩,(differs he hn).1⟩))
    exact (T.inside z).2.trans_eq hh
  have hu := closure_minimal him (isClosed_le continuous_const (hc.comp T.lipschitz.continuous))
  rw [closure_Ico hp.ne] at hu
  exact fun z hz => ⟨(T.inside z).1,hu hz⟩

theorem depart (h : δ < slackY) (he : Agree 2049 N M) (hs : s ≤ d) (hb : T.go s ∈ boxY) :
    ∃ t ∈ Icc s d, Y (T.go t) = 1/128 ∧ (T.go t).1 = 1/128 ∧
      |(T.go t).2| ≤ 3/16 ∧ ∀ z ∈ Icc t d, T.go z ∈ dry (hills M) (400-δ) := by
  let g := Y ∘ T.go
  let F := Icc s d ∩ g ⁻¹' {(1/128:ℝ)}
  have hg : Continuous g := Y_cont.comp T.lipschitz.continuous
  have hf : IsCompact F :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  have h0 : g s ≤ edgeY := by
    have ha := upright hb.2 ⟨hb.1.1,hb.1.2.trans (by norm_num [edgeY])⟩
    exact (congrArg Prod.fst ha).trans_le hb.1.2
  have h1 : g d = 1 := by simp [g,T.stop]
  have hv : F.Nonempty := by
    obtain ⟨u,hu,hy⟩ := intermediate_value_Icc hs hg.continuousOn
      (show (1/128:ℝ) ∈ Icc (g s) (g d) from
        ⟨h0.trans (by norm_num [edgeY]),(by norm_num : (1/128:ℝ) ≤ 1).trans_eq h1.symm⟩)
    exact ⟨u,hu,hy⟩
  obtain ⟨t,⟨ht,hy⟩,hl⟩ := hf.exists_isMaxOn hv continuousOn_id
  change g t = 1/128 at hy
  have ha : δ < 400*S ((1/128)/2) := h.trans_le
    (mul_le_mul_of_nonneg_left (smoothTransition.monotone (by norm_num [edgeY])) (by norm_num))
  obtain ⟨hy',hx,_⟩ := local_gate (T.inside t) ⟨by norm_num,le_rfl⟩ ha hy
  refine ⟨t,ht,hy,hy',hx,?_⟩
  intro z hz
  have hh : hills N (T.go z) = hills M (T.go z) := by
    by_contra hn
    have hh' := differs he hn
    have hyz : g z < 1/128 := hh'.2.2.trans_lt
      (hh'.2.1.trans (by norm_num [edgeY]))
    obtain ⟨u,hu,he'⟩ := intermediate_value_Icc hz.2 hg.continuousOn
      (show (1/128:ℝ) ∈ Icc (g z) (g d) from
        ⟨hyz.le,(by norm_num : (1/128:ℝ) ≤ 1).trans_eq h1.symm⟩)
    have hu' : u ≤ t := hl (show u ∈ F from ⟨⟨(ht.1.trans hz.1).trans hu.1,hu.2⟩,he'⟩)
    exact hyz.ne ((congrArg g (hu.1.antisymm (hu'.trans hz.1))).trans he')
  exact ⟨(T.inside z).1,(T.inside z).2.trans_eq hh⟩

end Descent
end Detours
