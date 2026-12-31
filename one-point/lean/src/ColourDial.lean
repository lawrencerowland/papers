import LimitView
/-! A dial names a closed intermediate palette. The alternating digits in its code leave infinitely many places to distinguish the marks. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}

def writeCode (z y : Hue) : Hue := fun n =>
  if n < 3 then y n else if (n-3)%2 = 0 then z ((n-3)/2) else y n

def codeOf (y : Hue) : Hue := fun n => y (2*n+3)

def dialList (z : Hue) : Album := fun i =>
  writeCode z (fun n => if n < 2 then mixedList i n else
    if n = 2 then 0 else dot i ((n-4)/2))

def allowance (z : Hue) : Shade := (rule₀ ∩ rule₁) ∪
  ((rule₀ ∪ rule₁) ∩ {y | y 2 = 0 ∧ codeOf y = z})

theorem code_written (z y : Hue) : codeOf (writeCode z y) = z := by
  funext n
  simp only [codeOf,writeCode,if_neg (show ¬2*n+3 < 3 by omega),
    show (2*n+3-3)%2 = 0 by omega,if_pos,show (2*n+3-3)/2 = n by omega]

theorem code_cont : Continuous codeOf := continuous_pi fun _ => continuous_apply _

theorem write_cont (y : Hue) : Continuous (fun z => writeCode z y) := by
  refine continuous_pi fun n => ?_
  by_cases b : n < 3
  · simp only [writeCode,if_pos b];exact continuous_const
  by_cases u : (n-3)%2 = 0
  · simp only [writeCode,if_neg b,if_pos u];exact continuous_apply _
  · simp only [writeCode,if_neg b,if_neg u];exact continuous_const

theorem dial_list_cont : Continuous dialList := continuous_pi fun _ => write_cont _

theorem dial_list_inj (z : Hue) : Injective (dialList z) := by
  intro i j h
  apply dot_inj
  funext n
  have b (i : ℕ) : dialList z i (2*n+4) = dot i n := by
    simp only [dialList,writeCode,if_neg (show ¬2*n+4 < 3 by omega),
      if_neg (show ¬(2*n+4-3)%2 = 0 by omega),if_neg (show ¬2*n+4 < 2 by omega),
      if_neg (show 2*n+4 ≠ 2 by omega),show (2*n+4-4)/2 = n by omega]
  rw [←b,←b,h]

theorem allowance_closed (z : Hue) : IsClosed (allowance z) :=
  (first_rules.1.inter first_rules.2).1.union ((first_rules.1.union first_rules.2).1.inter
    ((isClosed_eq (continuous_apply _) continuous_const).inter (isClosed_eq code_cont continuous_const)))

theorem allowance_in (z : Hue) : rule₀ ∩ rule₁ ⊆ allowance z := subset_union_left _ _

theorem allowance_out (z : Hue) : allowance z ⊆ rule₀ ∪ rule₁ :=
  by rintro _ (h|h);exact Or.inl h.1;exact h.1

theorem allowance_proper (z : Hue) : allowance z ≠ univ :=
  fun d => proper_rules.1 (Subset.antisymm (subset_univ _) (d ▸ allowance_out z))

theorem dial_separate (z : Hue) : dialList z 0 ∉ rule₀ ∧ dialList z 1 ∉ rule₁ :=
  ⟨one_ne_zero,one_ne_zero⟩

theorem dial_allowed (z : Hue) : range (dialList z) ⊆ allowance z := by
  rintro _ ⟨i,rfl⟩
  have b := mixed_allowed (mem_range_self i)
  exact Or.inr ⟨b,rfl,code_written _ _⟩

theorem dial_identity (h : range (dialList y) ⊆ allowance z) : y = z := by
  have b := (h (mem_range_self 0)).resolve_left (fun a => (dial_separate y).1 a.1)
  exact (code_written y _).symm.trans b.2.2

theorem excluded_mixed (z : Hue) : mixedList 0 ∉ allowance z := by
  rintro (h|h)
  · exact mixed_out.1 h.1
  exact one_ne_zero (α:=Digit) h.2.1

end
end Lens

#print axioms Lens.code_written
#print axioms Lens.code_cont
#print axioms Lens.write_cont
#print axioms Lens.dial_list_cont
#print axioms Lens.dial_list_inj
#print axioms Lens.allowance_closed
#print axioms Lens.allowance_in
#print axioms Lens.allowance_out
#print axioms Lens.allowance_proper
#print axioms Lens.dial_separate
#print axioms Lens.dial_allowed
#print axioms Lens.dial_identity
#print axioms Lens.excluded_mixed
