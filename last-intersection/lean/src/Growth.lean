import Greedy
open Set Function
namespace Feedback
variable {n m k l b t i j r s u v p q a d h z : ℕ}
variable {A B R E D U V : Set ℕ+}
variable {P Q Y : Block} {Dly : Block → ℕ} {x y zed : Tape} {F : Finset Block}

structure Book (R : Set ℕ+) (Dly : Block → ℕ) where
  words : Finset Block
  last : Block
  mem : last ∈ words
  biggest : ∀ P ∈ words, P.size ≤ last.size
  together : chain Dly words
  supported : ∀ P ∈ words, fits R P 0

theorem extend_ends (w : estimate R Dly) (B : Book R Dly) :
    ∃ (Y : Block), B.last.size < Y.size ∧ fits R Y 0 ∧
      ∀ P ∈ B.words, carries Dly P Y := by
  let Q := B.last
  have g : ∀ P ∈ B.words, carries Dly P Q :=
    fun P p => B.together P p _ B.mem (B.biggest _ p)
  obtain ⟨s,d,_,f⟩ := w Q (B.supported Q B.mem) Q.size
  obtain ⟨x,a,b⟩ := fill B.together R Q.size s
  let y := paste x blank Q s
  let zed := paste blank y Q 0
  have q := Q.big
  have u : allowed R y Q.size (s+Q.size) :=
    paste_allowed a (fun _ i j => (Nat.not_lt_of_le i j).elim) f
  have v : allowed R zed 0 (s+Q.size) :=
    paste_allowed (fun _ i j => (Nat.not_lt_of_le i j).elim)
      (by rw [zero_add]; exact u) (B.supported Q B.mem)
  have m : covers Dly R B.words y Q.size (s+Q.size) :=
    paste_covers d le_rfl (fun P e _ _ _ _ => g P e) b (skip _ _ _ _ _)
  have h : covers Dly R B.words zed 0 (s+Q.size) :=
    paste_covers le_rfl (by omega) (fun P e _ _ _ _ => g P e)
      (skip _ _ _ _ _) (by rw [zero_add]; exact m)
  have p : matchAt zed Q 0 := puts _ _ _ _
  have j : matchAt zed Q s := by
    refine transport (puts x blank Q s) d le_rfl ?_
    intro i t _
    simp [zed,y,paste,show ¬ i<Q.size by omega]
  refine ⟨⟨s+Q.size,zed,by omega⟩,show Q.size < s+Q.size by omega,?_,?_⟩
  · intro i t e
    rw [zero_add]
    exact v i (Nat.zero_le i) t e
  intro P e
  have l := (g P e).small
  refine ⟨show P.size ≤ s+Q.size by omega,nest p (g P e).head (by omega),?_,?_⟩
  · change matchAt zed P (s+Q.size-P.size)
    rw [show s+Q.size-P.size = s+(Q.size-P.size) by omega]
    exact nest j (g P e).tail (by omega)
  intro a' b' f' u'
  change b' ≤ s+Q.size at f'
  obtain ⟨i,i₁,i₂,i₃⟩ := w P (B.supported P e) (a'+P.size)
  have i₄ : i+2*P.size ≤ b' := by unfold span at u'; omega
  obtain ⟨t,_,_,z⟩ := h P e i (Nat.zero_le i) (by omega) i₃ a' b' u' i₁ i₄
  exact ⟨t,z⟩

theorem advance (w : estimate R Dly) (B : Book R Dly) :
    ∃ C : Book R Dly, B.words ⊆ C.words ∧ B.last.size < C.last.size := by
  classical
  obtain ⟨Y,t,f,c⟩ := extend_ends w B
  let F := insert Y B.words
  have a : ∀ P ∈ F, P.size ≤ Y.size := by
    intro P p
    rcases Finset.mem_insert.mp p with rfl|b
    · exact le_rfl
    exact (c P b).small
  have g : chain Dly F := by
    intro P p Q q r
    rcases Finset.mem_insert.mp q with e|b
    · subst Q
      rcases Finset.mem_insert.mp p with e|d
      · subst P
        exact itself _ _
      exact c P d
    rcases Finset.mem_insert.mp p with e|d
    · subst P
      have := B.biggest Q b
      omega
    exact B.together P d Q b r
  have h : ∀ P ∈ F, fits R P 0 := by
    intro P p
    rcases Finset.mem_insert.mp p with e|b
    · exact e.symm ▸ f
    exact B.supported P b
  exact ⟨⟨F,Y,Finset.mem_insert_self _ _,a,g,h⟩,Finset.subset_insert _ _,t⟩

end Feedback

#print axioms Feedback.extend_ends
#print axioms Feedback.advance
