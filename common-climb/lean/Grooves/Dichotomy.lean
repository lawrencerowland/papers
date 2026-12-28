import Grooves.TiltMatch
import Grooves.Ceiling
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

open Route

theorem flat_examples (N : Ruler) (h : Flat N) (δ ε M : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 ≤ M) :
    ∃ f g : Plane → ℝ, Matched f g ∧ (∀ p, |f p-g p| ≤ δ) ∧
      (∀ d b, fitsR N f d b ↔ N.step P Q ≤ d ∧ 400 ≤ b) ∧
      ∀ R : Ruler, fitsR R f (R.step P Q+ε) 400 ∧
        fitsR R g (R.step P Q+ε) 400 ∧ 400+M < price R f g := by
  obtain ⟨e,he,hf⟩ := h
  obtain ⟨A,hA⟩ := Tilt.choose (lt_min he.1 (show 0 < ε/2 by linarith))
  obtain ⟨B,hm,hd,_,hp⟩ := A.enough δ M hδ hM
  refine ⟨_,_,hm,hd,A.full_record B (hA.trans (min_le_left _ _)) hf,?_⟩
  intro R
  have hnear := A.close_distance B R
    (show 12*A.β ≤ ε by linarith [hA.trans (min_le_right _ _)])
  exact ⟨hnear,fits_turn (A.admissible B) hnear,hp R⟩

theorem grid_examples (δ ε M : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 ≤ M) :
    ∃ f g : Plane → ℝ, Matched f g ∧ (∀ p, |f p-g p| ≤ δ) ∧
      (∀ d b, fitsR coordinate f d b ↔ 4 ≤ d ∧ 400 ≤ b) ∧
      ∀ R : Ruler, fitsR R f (R.step P Q+ε) 400 ∧
        fitsR R g (R.step P Q+ε) 400 ∧ 400+M < price R f g := by
  have he : coordinate.step P Q = 4 := by norm_num [Ruler.step,coordinate,P,Q]
  rw [← he]
  exact flat_examples coordinate coordinate_flat δ ε M hδ hε hM

theorem dichotomy (N : Ruler) :
    Flat N ↔ ∃ f₀ : Plane → ℝ, Admissible f₀ ∧ ∀ M : ℝ,
      ∃ f g : Plane → ℝ, Matched f g ∧
        (∀ d b, fitsR N f d b ↔ fitsR N f₀ d b) ∧ M < price N f g := by
  constructor
  · intro h
    obtain ⟨f₀,g₀,hm,_,hr,_⟩ := flat_examples N h 1 1 0 zero_lt_one zero_lt_one le_rfl
    refine ⟨f₀,hm.2.1,?_⟩
    intro M
    obtain ⟨f,g,hm',_,hr',hh⟩ := flat_examples N h 1 1 |M| zero_lt_one zero_lt_one (abs_nonneg _)
    exact ⟨f,g,hm',fun d b => (hr' d b).trans (hr d b).symm,
      lt_trans (by linarith [le_abs_self M]) (hh N).2.2⟩
  rintro ⟨f₀,hf₀,h⟩
  by_contra hn
  obtain ⟨B,hB⟩ := fixed_record hn hf₀
  obtain ⟨f,g,hm,hr,hh⟩ := h B
  exact hh.not_ge (hB f g hm hr N)

theorem fixed_euclidean (f₀ : Plane → ℝ) (h : Admissible f₀) :
    ∃ B : ℝ, ∀ f g, Matched f g →
      (∀ d b, fitsR euclidean f d b ↔ fitsR euclidean f₀ d b) →
      ∀ R, price R f g ≤ B :=
  fixed_record euclidean_round h

theorem diagonal_cost (f g : Plane → ℝ) (h : Matched f g) (b : ℝ)
    (hd : fitsR euclidean f (euclidean.step P Q) b) (N : Ruler) :
    price N f g ≤ b :=
  direct_shared euclidean_round h hd N

theorem exact_route (N : Ruler) (hn : ¬ Flat N) (f g : Plane → ℝ) (h : Matched f g)
    (hd : fitsR N f (N.step P Q) 400) (R : Ruler) :
    price R f g = 400 := by
  refine le_antisymm (direct_shared hn h hd R) (cost_at_least h ?_)
  intro b d hh
  obtain ⟨T,hT⟩ := (shared_iff (pair_ok h)).mpr hh
  exact (h.2.2.2.2.2.2.2.2.2.2.1 R b).mp ⟨d,T,hT _ (Or.inl rfl)⟩

end Sharp
end Grooves
