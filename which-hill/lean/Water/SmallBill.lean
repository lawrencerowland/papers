import Water.RouteDry

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


open RootRidge (wiggle slide slide_in)
open scoped NNReal

/-! On a fixed walk of bounded speed, a small change in the
gradient gives a small change in total descent, however many
individual drops the walk includes. -/

theorem compare {f g : ℝ → ℝ} {K : ℝ≥0} (hd : Within f d)
    (hK : LipschitzOnWith K (g-f) times) : Within g (d+2*(K:ℝ)) := by
  intro n τ hm ha hb
  have ht (i : ℕ) (hi : i ≤ n) : τ i ∈ times :=
    ⟨ha ▸ hm (Nat.zero_le i),hb ▸ hm hi⟩
  refine le_trans (b := ∑ i ∈ Finset.range n,
    (max (f (τ i)-f (τ (i+1))) 0 + (K:ℝ)*(τ (i+1)-τ i))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    have hu := Finset.mem_range.mp hi
    have hs := hK.dist_le_mul _ (ht i hu.le) _ (ht _ hu)
    have hv := hm (Nat.le_succ i)
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hv),
      Pi.sub_apply,Pi.sub_apply] at hs
    apply max_le
    · linarith [(abs_le.mp hs).2,le_max_left (f (τ i)-f (τ (i+1))) 0]
    · exact add_nonneg (le_max_right ..) (mul_nonneg K.coe_nonneg (sub_nonneg.mpr hv))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub,hb,ha]
  linarith [hd n τ hm ha hb]

theorem slope_bound {f g : Plane → ℝ} (hf : Admissible f) (hg : Admissible g)
    (hd : 0 < d) (hn : Movie.near 1 d g f) :
    LipschitzOnWith d.toNNReal (g-f) frame := by
  have hf' := hf.smooth.differentiable (by simp)
  have hg' := hg.smooth.differentiable (by simp)
  refine frame_convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ) (fun x _ => (hg'.sub hf') x)
    (fun x hx => NNReal.coe_le_coe.mp ?_)
  rw [coe_nnnorm,Real.coe_toNNReal d hd.le,fderiv_sub (hg' x) (hf' x)]
  apply ContinuousLinearMap.opNorm_le_bound _ hd.le
  intro v
  have he := (hn x hx).2 1 le_rfl
  rw [dist_eq_norm] at he
  have hh := (iteratedFDeriv ℝ 1 g x - iteratedFDeriv ℝ 1 f x).le_opNorm
    (fun _ => v)
  rw [Fin.prod_univ_one,ContinuousMultilinearMap.sub_apply,iteratedFDeriv_one_apply,
    iteratedFDeriv_one_apply] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))

theorem stable {p : ℝ → Plane} {K : ℝ≥0} (hp : MapsTo p times frame)
    (hk : LipschitzOnWith K p times) (hc : Within (reference ∘ p) 400) (ha : 0 < a) :
    ∃ b > (0:ℝ), ∀ t ∈ Ioo (0:ℝ) b, ∃ c < 400+a, Within (film t ∘ p) c := by
  let d := a/(2*((K:ℝ)+1))
  have hd : 0 < d := by unfold d;positivity
  obtain ⟨b,hb,h⟩ := Movie.from_smooth in_motion 1 hd
  refine ⟨b,hb,fun t ht => ?_⟩
  have hn := h t ht
  rw [initial] at hn
  have hi := slope_bound (peaks 99).1 (only_time t).1 hd hn
  have hl : LipschitzOnWith (d.toNNReal*K) ((film t ∘ p) - (reference ∘ p)) times :=
    hi.comp hk hp
  refine ⟨_,?_,compare hc hl⟩
  rw [NNReal.coe_mul,Real.coe_toNNReal d hd.le]
  have he : d*(2*((K:ℝ)+1)) = a := div_mul_cancel₀ _ (by positivity)
  linarith

end Water.Track
