import Bins

/- Equality of histograms of bin totals. Integer vectors can encode
   multisets of colours, and also exponents in a polynomial. -/
open Finset
open scoped Classical BigOperators
namespace Bins
namespace Mass
variable {I : Type*} [Fintype I] {q : ℕ} {S : Finset (I → ℤ)}

section
variable {R : Type*} [AddCommGroup R] {m : (I → ℤ) → R}

def Vanishes (q : ℕ) (S : Finset (I → ℤ)) (m : (I → ℤ) → R) :=
  ∀ c : I → Fin q, ∀ u : Fin q → ℤ,
    ∑ z ∈ S.filter (fun z => totals c z = u), m z = 0

noncomputable def live (S : Finset (I → ℤ)) (m : (I → ℤ) → R) :=
  S.filter (fun z => m z ≠ 0)

theorem mem_live {w : I → ℤ} : w ∈ live S m ↔ w ∈ S ∧ m w ≠ 0 := mem_filter

theorem difference {f g : (I → ℤ) → R}
    (h : ∀ c : I → Fin q, ∀ u : Fin q → ℤ,
      ∑ z ∈ S.filter (fun z => totals c z = u), f z =
      ∑ z ∈ S.filter (fun z => totals c z = u), g z) :
    Vanishes q S (fun w => f w - g w) := by
  intro c u
  rw [sum_sub_distrib,h c u,sub_self]

theorem trim (v : Vanishes q S m) : Vanishes q (live S m) m := by
  intro c u
  rw [←v c u]
  apply sum_subset
  · exact filter_subset_filter _ (filter_subset _ _)
  · intro z hz no
    by_contra ne
    obtain ⟨b,e⟩ := mem_filter.mp hz
    exact no (mem_filter.mpr ⟨mem_filter.mpr ⟨b,ne⟩,e⟩)

theorem no_single (v : Vanishes q S m) : Hidden q (live S m) := by
  intro w hw c
  by_contra! no
  have eq : (live S m).filter (fun z => totals c z = totals c w) = {w} := by
    ext z
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => by_contradiction fun d => no _ h.1 d h.2,fun h => h.symm ▸ ⟨hw,rfl⟩⟩
  have key := trim v c (totals c w)
  rw [eq,sum_singleton] at key
  exact (mem_filter.mp hw).2 key

/-- If after identifying the letters into q bins every sum of
    coefficients on equal exponents vanishes, the support is large.
    No order or characteristic restriction on the coefficients. -/
theorem terms (pos : 0 < q) (v : Vanishes q S m) (h : (live S m).Nonempty) :
    (q+1).factorial ≤ (live S m).card :=
  factorial pos h (no_single v)

end
section
variable {R : Type*} [LinearOrderedAddCommGroup R] {m : (I → ℤ) → R}
def positive (S : Finset (I → ℤ)) (m : (I → ℤ) → R) :=
  S.filter (fun z => 0 < m z)

def negative (S : Finset (I → ℤ)) (m : (I → ℤ) → R) :=
  S.filter (fun z => m z < 0)

theorem strict (v : Vanishes q S m) :
    Includes q (live S m) (positive S m) ∧ Includes q (live S m) (negative S m) := by
  constructor
  · intro w h c
    obtain ⟨hw,nw⟩ := mem_live.mp h
    by_contra! no
    have all : ∀ z ∈ S.filter (fun z => totals c z = totals c w), m z ≤ 0 := by
      intro z hz
      obtain ⟨b,e⟩ := mem_filter.mp hz
      by_contra! p
      exact no z (mem_filter.mpr ⟨b,p⟩) e
    have wm : w ∈ S.filter (fun z => totals c z = totals c w) := mem_filter.mpr ⟨hw,rfl⟩
    have l := sum_neg' all ⟨w,wm,lt_of_le_of_ne (all w wm) nw⟩
    rw [v] at l
    exact lt_irrefl _ l
  · intro w h c
    obtain ⟨hw,nw⟩ := mem_live.mp h
    by_contra! no
    have all : ∀ z ∈ S.filter (fun z => totals c z = totals c w), 0 ≤ m z := by
      intro z hz
      obtain ⟨b,e⟩ := mem_filter.mp hz
      by_contra! p
      exact no z (mem_filter.mpr ⟨b,p⟩) e
    have wm : w ∈ S.filter (fun z => totals c z = totals c w) := mem_filter.mpr ⟨hw,rfl⟩
    have l := sum_pos' all ⟨w,wm,lt_of_le_of_ne (all w wm) (Ne.symm nw)⟩
    rw [v] at l
    exact lt_irrefl _ l

theorem signed (hq : 0 < q) (v : Vanishes q S m) (h : (live S m).Nonempty) :
    (q+1).factorial ≤ 2 * (positive S m).card ∧
    (q+1).factorial ≤ 2 * (negative S m).card :=
  ⟨half hq h (no_single v) (strict v).1,half hq h (no_single v) (strict v).2⟩

/-- It suffices for just one of the two nonnegative weighted catalogues
    to have small support. The rival is allowed any finite support. -/
theorem recovery (hq : 0 < q) {f g : (I → ℤ) → R}
    (ng : ∀ w ∈ S, 0 ≤ g w)
    (size : 2 * (S.filter (fun w => 0 < f w)).card < (q+1).factorial)
    (h : ∀ c : I → Fin q, ∀ u : Fin q → ℤ,
      ∑ z ∈ S.filter (fun z => totals c z = u), f z =
      ∑ z ∈ S.filter (fun z => totals c z = u), g z) :
    ∀ w ∈ S, f w = g w := by
  intro w hw
  by_contra ne
  have m : w ∈ live S (fun z => f z - g z) := mem_live.mpr ⟨hw,sub_ne_zero.mpr ne⟩
  have key := (signed hq (difference h) ⟨w,m⟩).1
  have sub : positive S (fun z => f z - g z) ⊆ S.filter (fun z => 0 < f z) := by
    intro z hz
    obtain ⟨b,p⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨b,lt_of_le_of_lt (ng z b) (sub_pos.mp p)⟩
  exact not_le_of_gt size (key.trans (Nat.mul_le_mul_left 2 (card_le_card sub)))

end

end Mass
end Bins

#print axioms Bins.Mass.mem_live
#print axioms Bins.Mass.difference
#print axioms Bins.Mass.trim
#print axioms Bins.Mass.no_single
#print axioms Bins.Mass.terms
#print axioms Bins.Mass.strict
#print axioms Bins.Mass.signed
#print axioms Bins.Mass.recovery
