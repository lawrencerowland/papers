import LowerCheck

/-! Divide the proof into short blocks to limit peak memory during
elaboration. Endpoint arithmetic is checked by Lean. -/
namespace Eighteen.Lower

def Pass (T : Nat → Row) (N a b : Nat) :=
  ∀ i : Nat, a ≤ i → i < b → meets T N i = true

theorem block {T : Nat → Row} {N : Nat} (a b : Nat)
    (h : checkAll (fun i => meets T N (a+i)) (b-a) = true) : Pass T N a b := by
  intro i l u
  have e := checkAll_spec h (i:=i-a) (by omega)
  rwa [Nat.add_sub_of_le l] at e

theorem append {T : Nat → Row} {N a b c : Nat} (h : Pass T N a b)
    (k : Pass T N b c) : Pass T N a c := by
  intro i p q
  by_cases x : i < b
  · exact h i p x
  · exact k i (by omega) q

end Eighteen.Lower
