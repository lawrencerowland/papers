import Water.DistinctFlag

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

/-- One changed position on the middle line defeats every allowed
pair from the crossing test, even if both complete profiles are given.
The two frames may depend on k and the first heights need not agree. -/
theorem paired_cuts (hd : 0 < d) :
    ∃ p ∈ frame, p.1 ∈ Ioo (0:ℝ) d ∧ p.2 = 0 ∧
    ∀ k : ℝ, Grid k → k⁻¹ < p.1/2 →
      ∃ t s : ℝ, film t p ≠ reference p ∧ film s p ≠ reference p ∧
      (∀ y : ℝ, film t (k⁻¹,y) = film s (k⁻¹,y)) ∧
      (∀ y : ℝ, film t ((k+spacing)⁻¹,y) = film s ((k+spacing)⁻¹,y)) ∧
        400 ∈ floors (film t) ∧ 400 ∈ floors (film s) ∧
        ¬ Thread.finiteAt (film t) 400 ∧ Thread.finiteAt (film s) 400 := by
  obtain ⟨M,hM,h⟩ := pick_both
  obtain ⟨m,hm⟩ := exists_nat_gt (max M d⁻¹)
  obtain ⟨hm₁,hm₂⟩ := max_lt_iff.mp hm
  have hm' : (m:ℝ) < m*π := by nlinarith [pi_gt_three]
  have hp : M < (m:ℝ)*π := hm₁.trans hm'
  have hp' : 128 ≤ (m:ℝ)*π := by linarith
  have hh := line_position hd (k:=(m:ℝ)*π) (max_lt_iff.mpr ⟨by linarith,hm₂.trans hm'⟩)
  refine ⟨centreMark (m*π),hh.2,hh.1,rfl,fun k hk hx => ?_⟩
  change k⁻¹ < ((m:ℝ)*π)⁻¹/2 at hx
  have hx₁ : k⁻¹ < ((m:ℝ)*π)⁻¹ := by linarith [hh.1.1]
  have hx₂ : (k+spacing)⁻¹ < k⁻¹ := (inv_lt_inv₀
    (by linarith [spacing_ok.1,hk.big]) (by linarith [hk.big])).mpr (by linarith [spacing_ok.1])
  have hk' := (inv_lt_inv₀ (by linarith [hk.big]) (by linarith [hp'])).mp hx₁
  obtain ⟨v,hv,hmv,u,hu,he⟩ := h k (hp.trans hk')
  obtain ⟨hz,h₁,h₂⟩ := locked_phases hk hu hv hmv he
  obtain ⟨hl,hr⟩ := both_changed hp' hk hu hv hz
  obtain ⟨t,_,ht,h₃⟩ := frame_after hp' (u:=u) ⟨hu.1.le,by linarith [hu.2]⟩
  obtain ⟨s,_,hs,h₄⟩ := frame_after hp' (u:=v) ⟨by linarith [hv.1],by linarith [hv.2]⟩
  refine ⟨t,s,?_,?_,fun y => ?_,fun y => ?_,?_,?_,?_,?_⟩
  · rw [centreMark,h₃ _ le_rfl]
    exact hl
  · rw [centreMark,h₄ _ le_rfl]
    exact hr
  · rw [h₃ _ hx₁.le,h₄ _ hx₁.le]
    exact matching_cut (by linarith [hk.big]) (by linarith [hu.2]) hv.1.le h₁ y
  · rw [h₃ _ (hx₂.trans hx₁).le,h₄ _ (hx₂.trans hx₁).le]
    exact matching_cut (by linarith [hk.big,spacing_ok.1]) (by linarith [hu.2]) hv.1.le h₂ y
  · rw [(tells _).1,ht];linarith [hu.2]
  · rw [(tells _).1,hs];linarith [hv.2]
  · rw [(tells _).2,ht];exact fun h' => (not_le.mpr hu.2) h'.1
  · rw [(tells _).2,hs];exact ⟨by linarith [hv.1],by linarith [hv.2]⟩

end Water.Track
