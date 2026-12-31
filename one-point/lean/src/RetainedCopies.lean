import MinimalEntry
/-! The times making copies of a fixed finite list, in a specified congruence class zero, themselves pass the return test. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {A S B : Dates} {t m d : ℕ} {i j : ℕ × ℕ+}

def copyOffsets (S : Dates) (i : ℕ × ℕ+) : Dates :=
  {t | i.2.val ∣ t ∧ matchAt S (i.1+1) t}

theorem retained_zero (S : Dates) (i : ℕ × ℕ+) : 0 ∈ copyOffsets S i :=
  ⟨dvd_zero _,fun _ _ e => by rwa [zero_add]⟩

theorem retained_member (a : 0 ∈ S) (b : t ∈ copyOffsets S i) : t ∈ S := by
  simpa only [add_zero] using b.2 0 (Nat.succ_pos _) a

theorem retained_below (l : i.1 ≤ j.1) (v : i.2.val ∣ j.2.val) :
    copyOffsets S j ⊆ copyOffsets S i := by
  rintro _ ⟨p,h⟩
  exact ⟨dvd_trans v p,fun _ e => h _ (lt_of_lt_of_le e (Nat.succ_le_succ l))⟩

theorem retained_sum (b : t ∈ copyOffsets S i)
    (a : m ∈ copyOffsets S (t+i.1,i.2)) : t+m ∈ copyOffsets S i := by
  refine ⟨Nat.dvd_add b.1 a.1, fun j l e => ?_⟩
  rw [Nat.add_comm t m,Nat.add_assoc]
  exact a.2 _ (by dsimp;omega) (b.2 _ l e)

theorem retained_positive (a : positive S) (i : ℕ × ℕ+) : positive (copyOffsets S i) := by
  intro L
  refine (positive_power a i.2.val i.2.property (L+i.1+1)).weaken ?_
  rintro t ⟨b,l⟩ j u ⟨v,g⟩
  refine ⟨Nat.dvd_add b v,fun k d h => ?_⟩
  rw [Nat.add_assoc]
  exact l _ (by omega) (g k d h)

theorem retained_use (a : positive S) (i : ℕ × ℕ+)
    (l : ∀ t ∈ copyOffsets S i, 0 < t → t ∈ A) : A ∈ central :=
  seed_central (retained_positive a i) (retained_zero _ _) l

theorem retained_late (a : positive S) (i : ℕ × ℕ+) :
    Often (fun t => 0 < t ∧ t ∈ copyOffsets S i) := by
  obtain ⟨h,p⟩ := positive_power a i.2.val i.2.property (i.1+1)
  refine ⟨h+1,fun n => ?_⟩
  obtain ⟨u,l,r,j⟩ := p (n+1)
  exact ⟨u,by omega,by omega,by omega,j⟩
end
end Lens

#print axioms Lens.retained_zero
#print axioms Lens.retained_member
#print axioms Lens.retained_below
#print axioms Lens.retained_sum
#print axioms Lens.retained_positive
#print axioms Lens.retained_use
#print axioms Lens.retained_late
