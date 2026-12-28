import Grooves.Rings

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape

/-- A pair for which the only price of knowing the map is the choice of path.
    N is any ruler in the existing papers, with axis unit one. -/
def Matched (f g : Plane → ℝ) : Prop :=
  f ≠ g ∧ Admissible f ∧ Admissible g ∧ bestPass f = 400 ∧ bestPass g = 400 ∧
  Measure.map f ground = Measure.map g ground ∧
  (∀ x ∈ strip, columnLaw f x = columnLaw g x) ∧
  (∀ x ∈ strip, columnValues f x = columnValues g x) ∧
  (∀ x ∈ strip, sSup (columnValues f x) = sSup (columnValues g x)) ∧
  (∀ N d b, fitsR N f d b ↔ fitsR N g d b) ∧
  (∀ N b, (∃ d, fitsR N f d b) ↔ 400 ≤ b) ∧
  (∀ N b, (∃ d, fitsR N g d b) ↔ 400 ≤ b)

theorem known_iff (B : Pulse) (N : Ruler) (b : ℝ) :
    (∃ d, fitsR N (hill B) d b) ↔ 400 ≤ b := by
  constructor
  · rintro ⟨d,h⟩
    exact cheapest B h
  intro h
  obtain ⟨d,hd⟩ := known B N
  exact ⟨d,legible.bigger hd h⟩

theorem matched (B : Pulse) (h : hill B ≠ turn (hill B)) :
    Matched (hill B) (turn (hill B)) := by
  have hh := admissible B
  refine ⟨h,hh,turn_ok hh,(passes B).1,(passes B).2,(turn_law hh).symm,
    fun x _ => column_laws B x,fun x _ => columns B x,
    fun x _ => congrArg sSup (columns B x),record hh,known_iff B,?_⟩
  intro N b
  simp only [← record hh,known_iff]

theorem separated {n : ℕ} {a : ℝ} (hn : 0 < n) (ha : a ∈ Icc (0:ℝ) 6)
    (h : 1/100 < 2*(n:ℝ)*a) :
    hill (train n ha) ≠ turn (hill (train n ha)) := by
  intro he
  obtain ⟨d,T,hT⟩ := known (train n ha) euclidean
  have hh : Landscape.Shared euclidean {hill (train n ha),turn (hill (train n ha))} 400 d := by
    rw [← he,Set.pair_eq_singleton]
    refine ⟨T,?_⟩
    intro f hf
    rw [mem_singleton_iff.mp hf]
    exact hT
  linarith [forced hn ha hh]

/-- A single pair works for all rulers. No resolution is imposed on the route. -/
theorem arbitrary (δ M : ℝ) (hd : 0 < δ) (hM : 0 ≤ M) :
    ∃ f g : Plane → ℝ, Matched f g ∧ (∀ p, |f p - g p| ≤ δ) ∧
      ∀ (N : Ruler) (b d : ℝ), Landscape.Shared N {f,g} b d → 400+M < b := by
  let a := min 6 (δ/2)
  have hp : 0 < a := lt_min (by norm_num) (by linarith)
  have ha : a ∈ Icc (0:ℝ) 6 := ⟨hp.le,min_le_left _ _⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((M+1)/(2*a))
  have hi := (div_lt_iff₀ (by linarith : 0 < 2*a)).mp hn
  have h0 : 0 < n := by
    by_contra! hn'
    rw [show n = 0 by omega,Nat.cast_zero,zero_mul] at hi
    linarith
  refine ⟨_,_,matched _ (separated h0 ha (by linarith)),fun p =>
    (difference n ha p).trans (by linarith [show a ≤ δ/2 from min_le_right _ _]),?_⟩
  intro N b d hh
  linarith [forced h0 ha hh]

theorem hundred :
    ∃ f g : Plane → ℝ, Matched f g ∧ (∀ p, |f p - g p| ≤ 12) ∧
      ∀ (N : Ruler) (b d : ℝ), Landscape.Shared N {f,g} b d → 1599.99 ≤ b := by
  have h : (6:ℝ) ∈ Icc (0:ℝ) 6 := by norm_num
  have hn : 0 < (100:ℕ) := by decide
  refine ⟨_,_,matched _ (separated hn h (by norm_num)),
    fun p => (difference 100 h p).trans (by norm_num),?_⟩
  intro N b d hh
  have he := forced hn h hh
  norm_num at he ⊢
  linarith

end Grooves
