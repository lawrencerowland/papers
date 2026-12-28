import Grooves.Strict

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape Route

/-- The same affordable walk must serve on both maps. -/
def fees (N : Ruler) (f g : Plane → ℝ) : Set ℝ :=
  {b | ∃ d, OneWalk N {f,g} b d}

def price (N : Ruler) (f g : Plane → ℝ) : ℝ := sInf (fees N f g)

variable {f g : Plane → ℝ} {δ L : ℝ} {N : Ruler}

theorem bounded_below (N : Ruler) (f g : Plane → ℝ) : BddBelow (fees N f g) := by
  refine ⟨0,?_⟩
  rintro b ⟨d,T,hT⟩
  let τ (i : ℕ) := 2 * (i:ℝ) - 1
  have hm : Monotone τ := by
    intro i j hij
    unfold τ
    have h : (i:ℝ) ≤ j := by exact_mod_cast hij
    linarith
  exact (Finset.sum_nonneg (fun _ _ => le_max_right _ _)).trans
    (hT f (Or.inl rfl) 1 τ hm (by norm_num [τ]) (by norm_num [τ]))

theorem cost_at_least (h : Matched f g) {b : ℝ}
    (ha : ∀ B d, OneWalk N {f,g} B d → b ≤ B) : b ≤ price N f g := by
  obtain ⟨L,hL⟩ := some_walk h
  exact le_csInf ⟨L,8,hL N⟩ (by rintro B ⟨d,hd⟩;exact ha B d hd)

theorem unbounded (δ M : ℝ) (hd : 0 < δ) (hM : 0 ≤ M) :
    ∃ f g : Plane → ℝ, Matched f g ∧ (∀ p, |f p - g p| ≤ δ) ∧
      ∀ N, 400+M < price N f g := by
  obtain ⟨f,g,h,he,_,hp⟩ := no_ceiling δ (M+1) hd (by linarith)
  refine ⟨f,g,h,he,fun N => lt_of_lt_of_le ?_
    (cost_at_least h (fun b d hb => (hp N b d hb).le))⟩
  linarith

theorem hundred_price :
    ∃ f g : Plane → ℝ, Matched f g ∧ (∀ p, |f p - g p| ≤ 12) ∧
      ∀ N, 1599.99 ≤ price N f g := by
  obtain ⟨f,g,h,he,hp⟩ := hundred
  exact ⟨f,g,h,he,fun N => cost_at_least h (fun b d hb =>
    hp N b d ((shared_iff (pair_ok h)).mpr hb))⟩

theorem strict_bound (h : Matched f g) (hf : SlopeCap f L) (hg : SlopeCap g L) (N : Ruler) :
    price N f g < L := by
  have hh : ∀ u ∈ ({f,g} : TerrainSet), Admissible u ∧ SlopeCap u L := by
    intro u hu
    refine ⟨pair_ok h u hu,?_⟩
    rcases hu with rfl|hu
    · exact hf
    rw [mem_singleton_iff.mp hu]
    exact hg
  obtain ⟨b,hb,he⟩ := finite_saving N (Set.finite_singleton g |>.insert f) hh
  exact lt_of_le_of_lt (csInf_le (bounded_below N f g) ⟨8,he⟩) hb

/-- All prices for a prescribed slope cap and uniform vertical accuracy. -/
def prices (N : Ruler) (L δ : ℝ) : Set ℝ :=
  {c | ∃ f g, Matched f g ∧ SlopeCap f L ∧ SlopeCap g L ∧
    (∀ p, |f p - g p| ≤ δ) ∧ price N f g = c}

theorem ceiling_iff :
    IsLUB (prices N L δ) L ↔
    ∀ ε > (0:ℝ), ∃ f g, Matched f g ∧ SlopeCap f L ∧ SlopeCap g L ∧
      (∀ p, |f p - g p| ≤ δ) ∧ L-ε < price N f g := by
  constructor
  · intro h ε he
    by_contra h'
    have hu : L-ε ∈ upperBounds (prices N L δ) := by
      rintro _ ⟨f,g,hm,hf,hg,hδ,rfl⟩
      exact le_of_not_gt (fun ht => h' ⟨f,g,hm,hf,hg,hδ,ht⟩)
    linarith [h.2 hu]
  intro h
  constructor
  · rintro _ ⟨f,g,hm,hf,hg,hδ,rfl⟩
    exact (strict_bound hm hf hg N).le
  intro B hB
  by_contra! hn
  obtain ⟨f,g,hm,hf,hg,hδ,ht⟩ := h (L-B) (by linarith)
  have hu : price N f g ≤ B := hB (show price N f g ∈ prices N L δ from
    ⟨f,g,hm,hf,hg,hδ,rfl⟩)
  linarith

end Grooves
