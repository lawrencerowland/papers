import Together

namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {a b p j : Nat}

theorem enoughEss (w : b ≤ h) (y : a+b ≤ e+h) : a-e+b ≤ h := by
  rcases Nat.le_total a e with t|t
  · rw [Nat.sub_eq_zero_of_le t,Nat.zero_add]; exact w
  · rw [Nat.add_comm,← Nat.add_sub_assoc t,Nat.add_comm b a,
        Nat.sub_le_iff_le_add,Nat.add_comm h e]
    exact y

theorem directBuild (em : EM) (u : b ≤ a+1) (w : b ≤ h) (y : a+b ≤ e+h)
    (d : 3 ≤ k ∨ (2 ≤ k ∧ b ≤ e+1) ∨ (1 ≤ k ∧ b ≤ 1 ∧ a ≤ e)) :
    rendition m a b e h k := by
  obtain ⟨l,_,z⟩ := accounts m e b a
  refine ⟨requireAll m e b a,⟨⟨l,?_,?_⟩,?_⟩,methodFree em _ _ _ _ _⟩
  · rw [ordinary]; exact Nat.min_le_right _ _
  · rw [z,Nat.min_eq_right u]; exact enoughEss w y
  · have t := requestDepth m e b a
    rcases d with f | ⟨f,g⟩ | ⟨f,g,n⟩
    · exact Nat.le_trans t.1 f
    · exact Nat.le_trans (t.2.1 g) f
    · exact Nat.le_trans (t.2.2 g n) f

theorem pooledBuild (em : EM) (u : b ≤ a+1) (w : b ≤ h) (y : a+b < e+h)
    (z : 1 ≤ e) (f : e+1 < b) : rendition m a b e h 2 := by
  cases e with
  | zero => exact (Nat.not_succ_le_zero _ z).elim
  | succ p =>
    have t : p+1 ≤ b := Nat.le_of_succ_le (Nat.le_of_lt f)
    have b0 : p+1 ≤ a+1 := Nat.le_trans t u
    have v : a+b ≤ p+h := by
      rw [Nat.succ_add] at y
      exact Nat.le_of_succ_le_succ y
    have L := enoughEss w v
    let j := b-(p+1)
    have g : p+1+j = b := Nat.add_sub_of_le t
    obtain ⟨D,E,H,K⟩ := blockBill m (p+1) j
    have Y := accounts m p (p+1) a
    have n : p+1+j ≤ a+1 := Nat.le_trans (Nat.le_of_eq g) u
    refine ⟨pooled m a p j,⟨⟨⟨Y.1,D⟩,?_,?_⟩,?_⟩,?_⟩
    · rw [pooled,exCost,ordinary,noSingle,exCost,exCost,exCost,E]
      exact Nat.succ_le_succ (Nat.min_le_right _ _)
    · rw [pooled,essCost,Y.2.2,Nat.min_eq_right b0,noSingle,essCost,essCost,essCost,H,
        Nat.add_assoc,g]
      exact L
    · rw [pooled,depth,noSingle,depth,depth,depth]
      exact Nat.max_le.mpr ⟨(requestDepth _ _ _ _).2.1 (Nat.le_refl _),Nat.succ_le_succ K⟩
    · intro D W M k V i x d
      have o := pooledMeans em m a p j n M k V i x d
      rw [g] at o
      exact o

end Cell

#print axioms Cell.enoughEss
#print axioms Cell.directBuild
#print axioms Cell.pooledBuild
