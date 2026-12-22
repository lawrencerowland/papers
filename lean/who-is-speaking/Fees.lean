import Insist

namespace Cell
open Preimage Plan
variable {m : Nat}

theorem increment (r i : Nat) : min (i+1) r = min i r + extraCost r i := by
  unfold extraCost
  rcases Nat.lt_or_ge i r with h|h
  · rw [if_pos h,Nat.min_eq_left h,Nat.min_eq_left (Nat.le_of_lt h)]
  · rw [if_neg (Nat.not_lt_of_ge h),Nat.min_eq_right (Nat.le_succ_of_le h),Nat.min_eq_right h,Nat.add_zero]

theorem rest (n p : Nat) : n+1-p = (n-p)+(if n < p then 0 else 1) := by
  rcases Nat.lt_or_ge n p with h|h
  · rw [if_pos h,Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
  · rw [if_neg (Nat.not_lt_of_ge h),Nat.succ_sub h]

theorem accounts (m p r a : Nat) :
    uses m (requireAll m p r a) ∧
    cost (requireAll m p r a) = a + min (a+1) r ∧
    essCost (requireAll m p r a) = a-p + min (a+1) r := by
  induction a with
  | zero =>
    obtain ⟨w,t,u⟩ := needPrice m r 0
    have z := increment r 0
    rw [Nat.min_eq_left (Nat.zero_le r),Nat.zero_add (extraCost r 0)] at z
    rw [requireAll,cost,essCost,t,u,z,Nat.zero_sub]
    exact ⟨⟨True.intro,w⟩,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,t,u⟩ := needPrice m r (n+1)
    obtain ⟨b,c,d⟩ := callCost p n _ a
    rw [requireAll,cost,essCost,ih.2.1,ih.2.2,c,d,t,u,increment r (n+1),rest]
    refine ⟨⟨ih.1,b⟩,?_,?_⟩
    · rw [Nat.add_comm (extraCost _ _) 1,Nat.add_assoc,Nat.add_left_comm (min _ _) 1,
        Nat.add_assoc]
    · rw [Nat.add_comm (extraCost _ _),Nat.add_assoc,Nat.add_left_comm (min _ _),
        Nat.add_assoc]

theorem constructed (em : EM) (m p r a : Nat) :
    short (2^(m+1)+1) (requireAll m p r a) := by
  have h := legalPacked m
  refine smallOfPoint em (accounts m p r a).1 ⟨packed m,shade m 0,h,
    True.intro,.inr id,?_⟩
  exact (listMeaning em h _ _ _ _ (.inr id)).mpr
    ⟨True.intro,rfl,fun _ _ => ⟨.inr id, fun _ => id⟩⟩

end Cell

#print axioms Cell.increment
#print axioms Cell.rest
#print axioms Cell.accounts
#print axioms Cell.constructed
