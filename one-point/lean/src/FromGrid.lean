import MaskedWords
/-! A clear aligned start resets the mask at zero. On every positive coordinate the rank of a translated short block remains the local rank. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set Tape} {W : Dates} {D : Set Hue}
variable {c d e : Hue × Hue} {O : Set Tape}

theorem dressed_grid {α : Reel} (w : aligned α t n u f g) (l : clear (α t)) (b : i < n) :
    α (t+i) = dress u (f,g) i := by
  rw [w _ (b.trans (grows _)),framed,← early _ (b.trans (grows _)),dress]
  by_cases a : i = 0
  · subst i
    have e := w _ (pos n)
    rw [Nat.add_zero,framed,←early _ (pos n),at_zero] at e
    rw [e] at l
    have v : f (place n 0) = 0 := by simpa only [turn,zero_add] using l.2
    rw [v,if_pos rfl]
  · simp only [place,if_neg a]

theorem dressed_transfer (d : p n ∣ t) (w : aligned (reel (dark A)) t n v f g)
    (l : clear (reel (dark A) t)) (b : clear (dress u c t))
    (r : ∀ i < n, readAt n (reel u (t+i)) =
      readAt n (turn 0 h (reel (dark A) (t+i)))) :
    fit n (advance^[t] (dress u c)) (dress v ((f,g)+c+(0,h))) := by
  intro i q
  rw [shift,dress]
  have e := preserve (b:=if t+i = 0 then 0 else c.1 (rank (t+i))) (f:=c.2) (g:=c.2)
    (r _ q) rfl
  rw [e,turn_twice,dressed_grid w l q,dress,dress,turn_twice]
  have y : (if t+i = 0 then 0 else c.1 (rank (t+i))) = if i = 0 then 0 else c.1 (rank i) := by
    by_cases a : i = 0
    · subst i
      have j := congrArg (fun p : Bool × Digit × Chips n => p.2.1) (r 0 q)
      simp only [Nat.add_zero,readAt,turn,add_zero,l.2] at j
      simpa only [Nat.add_zero,dress,turn,j,zero_add,if_pos rfl] using b.2
    · have m := Nat.pos_of_ne_zero a
      rw [if_neg (by omega),if_neg a,rank_inside m (q.trans (grows _)) d]
  rw [y,zero_add]
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Pi.zero_apply,add_zero]
  split <;> simp [add_comm h,add_assoc]
end
end Lens

#print axioms Lens.dressed_grid
#print axioms Lens.dressed_transfer
