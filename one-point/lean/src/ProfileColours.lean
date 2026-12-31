import OpenProfile
/-! Two clopen rules on the first two colour digits. The unshared colours of a mixed list occur on opposite sides at its first two places. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P}

def rule₀ : Shade := {z | z 0 = 0}
def rule₁ : Shade := {z | z 1 = 0}

def ribbons (a b : ℕ → Digit) : Album := fun i n =>
  if n = 0 then a i else if n = 1 then b i else dot i (n-2)

def innerList := ribbons 0 0
def sideList := ribbons 0 (fun _ => 1)
def mixedList := ribbons (fun i => if i = 0 then 1 else 0) (fun i => if i = 0 then 0 else 1)
def spareList := ribbons (fun _ => 1) (fun _ => 1)

theorem distinct_ribbons (a b : ℕ → Digit) : Injective (ribbons a b) := by
  intro i j e
  apply dot_inj
  funext n
  simpa [ribbons] using congrFun e (n+2)

theorem first_rules : IsClopen rule₀ ∧ IsClopen rule₁ := by
  have p : IsClopen ({0} : Set Digit) := ⟨isClosed_discrete _,isOpen_discrete _⟩
  exact ⟨p.preimage (continuous_apply _),p.preimage (continuous_apply _)⟩

theorem inner_allowed : range innerList ⊆ rule₀ ∩ rule₁ := by
  rintro _ ⟨i,rfl⟩
  exact ⟨rfl,rfl⟩

theorem side_allowed : range sideList ⊆ rule₀ := by
  rintro _ ⟨i,rfl⟩
  exact rfl

theorem side_out : sideList 0 ∉ rule₁ := one_ne_zero

theorem mixed_allowed : range mixedList ⊆ rule₀ ∪ rule₁ := by
  rintro _ ⟨i,rfl⟩
  by_cases h : i = 0
  · subst i;exact Or.inr rfl
  · left
    simp [mixedList,ribbons,rule₀,h]

theorem mixed_out : mixedList 0 ∉ rule₀ ∧ mixedList 1 ∉ rule₁ :=
  ⟨one_ne_zero,one_ne_zero⟩

theorem mixed_first : range (shortList mixedList 0) ⊆ rule₁ := by
  rw [short_range]
  rintro _ ⟨i,rfl⟩
  change mixedList i.val ∈ rule₁
  rw [show i.val = 0 by omega]
  exact rfl

theorem spare_out : spareList 0 ∉ rule₀ ∪ rule₁ := by
  rintro (h|h) <;> exact one_ne_zero (α:=Digit) h

theorem proper_rules :
    rule₀ ∪ rule₁ ≠ univ ∧ rule₀ ∩ rule₁ ≠ univ ∧ rule₀ ≠ univ ∧ rule₁ ≠ univ :=
  ⟨fun e => spare_out (e.symm ▸ mem_univ _),fun e =>
    spare_out (Or.inl (show spareList 0 ∈ rule₀ ∩ rule₁ from e.symm ▸ mem_univ _).1),
    fun e => mixed_out.1 (e.symm ▸ mem_univ _),fun e => mixed_out.2 (e.symm ▸ mem_univ _)⟩

end
end Lens

#print axioms Lens.distinct_ribbons
#print axioms Lens.first_rules
#print axioms Lens.inner_allowed
#print axioms Lens.side_allowed
#print axioms Lens.side_out
#print axioms Lens.mixed_allowed
#print axioms Lens.mixed_out
#print axioms Lens.mixed_first
#print axioms Lens.spare_out
#print axioms Lens.proper_rules
