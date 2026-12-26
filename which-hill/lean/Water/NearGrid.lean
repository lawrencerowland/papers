import Water.TwoLost

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! Uniform separation away from the diagonal. The gain has flat ends,
so no uniform lower bound on its derivative is used. -/

structure FineGrid (k d : ℝ) : Prop extends StripGrid k d where
  away : ∀ u ∈ Icc (99:ℝ) 100, ∀ v ∈ Icc (99:ℝ) 100,
    1 ≤ k*(v-u) → (400*d)^2 < (2*Thread.gain v)^2-(2*Thread.gain u)^2

theorem choose_fine (M : ℝ) : ∃ k > M, ∃ d, FineGrid k d := by
  obtain ⟨k,hM,b,hb⟩ := choose_strip M
  let A := Icc (99:ℝ) 100
  let T : Set (ℝ × ℝ) := (A ×ˢ A) ∩ {p | 1 ≤ k*(p.2-p.1)}
  let D : ℝ × ℝ → ℝ := fun p => (2*Thread.gain p.2)^2 - (2*Thread.gain p.1)^2
  have hc : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const (by fun_prop))
  have ht : T.Nonempty :=
    ⟨(99,100),⟨⟨le_rfl,by norm_num⟩,⟨by norm_num,le_rfl⟩⟩,by
      change 1 ≤ k*(100-99)
      linarith [hb.big]⟩
  have hd : Continuous D := by
    have hg : Continuous Thread.gain := smoothTransition.continuous.comp
      (continuous_id.sub continuous_const)
    unfold D
    fun_prop
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn ht hd.continuousOn
  have he : p.1 < p.2 := by
    have hp' : 1 ≤ k*(p.2-p.1) := hp.2
    by_contra! hn
    nlinarith [hb.big]
  have hpos : 0 < D p := by
    have h := scaling hp.1.1 hp.1.2 he
    unfold D
    nlinarith [(Thread.gain_bound p.1).1]
  obtain ⟨d,hd₀,hd₁⟩ := exists_between (lt_min hb.pos
    (show 0 < D p / 200000 by positivity))
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hd₁
  refine ⟨k,hM,d,⟨hb.toGrid,hd₀,hl.trans hb.tiny,?_,?_⟩,?_⟩
  · intro u hu
    linarith [hb.wall u hu]
  · intro u hu
    linarith [hb.free u hu]
  intro u hu v hv hw
  have hm : D p ≤ D (u,v) := hmin ⟨⟨hu,hv⟩,hw⟩
  apply lt_of_lt_of_le _ hm
  nlinarith [hb.tiny]

end Water.Track
