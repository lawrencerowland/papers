import TapeLight
/-! A data bit can change only during the one instruction consulting an input edge. Any affected display observation lies at most one child earlier. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {α β : Reel}

theorem active_reel (h : reel (dark A) t ≠ reel (dark B) t) :
    ∃ k, whenCheck k ≤ t ∧ t < p (k+1) ∧ address A k ≠ address B k := by
  have b : 0 < t := Nat.pos_of_ne_zero fun q => h (by simp [q,at_zero,dark])
  obtain ⟨k,_,_,l,d,w|w|w|⟨⟨i,_,u⟩,w⟩⟩ := date (m:=0) b
  · exact (h (by rw [w,w])).elim
  · exact (h (by rw [w,w,check_dark,check_dark])).elim
  · exact (h (by rw [w,w,request_dark,request_dark])).elim
  exact ⟨k,by omega,l,fun e => h (by simp only [w,dark,probe,e])⟩

theorem extra_room (k : ℕ) : 2*p k ≤ whenCheck k := by
  rw [whenCheck,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ (by have := beyond k;omega)

theorem active_ink (h : ink (reel (dark A)) t ≠ ink (reel (dark B)) t) :
    ∃ k, whenCheck k ≤ t ∧ t < p (k+1) ∧ address A k ≠ address B k := by
  have b : slot t := by_contra fun a => h (by simp [ink,a])
  have u : reel (dark A) (t-p (rank t)) ≠ reel (dark B) (t-p (rank t)) :=
    fun e => h (by rw [ink,ink,e])
  obtain ⟨k,e,l,v⟩ := active_reel u
  have z := extra_room k
  have d := pos k
  have w := Nat.le_of_dvd (by omega : 0 < t-p (rank t)) b.2
  have q : rank t < k := by
    by_contra! r
    have : p (k+1) ≤ p (rank t+1) := expands.monotone (Nat.succ_le_succ r)
    omega
  have a := Nat.le_of_dvd (Nat.sub_pos_of_lt l)
    (Nat.dvd_sub l.le (divides (show rank t ≤ k+1 by omega))
      (dvd_trans (divides (Nat.le_succ (rank t))) b.2))
  have y : t ≠ p (k+1) := fun u => high b.1 ((divides (show rank t+1 ≤ k+1 by omega)).trans (dvd_of_eq u.symm))
  have := Nat.le_of_dvd b.1 (rank_div t)
  exact ⟨k,by omega,by omega,v⟩

def window (k t : ℕ) := 5*(whenCheck k - p k) ≤ t ∧ t < 5*p (k+1)

theorem one_window (a : window k t) (b : window l t) : k = l := by
  have r (k l) (a : window k t) (b : window l t) : l ≤ k := by
    by_contra! q
    have := expands.monotone (show k+1 ≤ l from q)
    have := extra_room l
    unfold window at a b
    omega
  exact le_antisymm (r l k b a) (r k l a b)

theorem active_tape (h : (beginTape A).val t ≠ (beginTape B).val t) :
    ∃ k, window k t ∧ address A k ≠ address B k := by
  have e : clear (reel (dark A) (t/5)) ↔ clear (reel (dark B) (t/5)) := by
    by_cases a : t/5=0
    · simp [a,clear,at_zero,dark]
    · exact same_lamp _ _ (Nat.pos_of_ne_zero a)
  have f : ink (reel (dark A)) (t/5) ≠ ink (reel (dark B)) (t/5) := by
    intro q
    apply h
    change stream (reel (dark A)) t = stream (reel (dark B)) t
    simp only [stream,flag,q,e]
  obtain ⟨k,a,b,u⟩ := active_ink f
  exact ⟨k,⟨by omega,by omega⟩,u⟩

theorem active_screen (h : screen (nextBit^[t] (beginTape A)) ≠ screen (nextBit^[t] (beginTape B))) :
    ∃ k, window k t ∧ address A k ≠ address B k := by
  obtain ⟨i,b⟩ := Function.ne_iff.mp h
  have z : ink (reel (dark A)) ((t+ (5*p i+3))/5) ≠ ink (reel (dark B)) ((t+ (5*p i+3))/5) := by
    intro q
    apply b
    rw [screen,screen,nextBit,Orbit.evaluate,Orbit.evaluate]
    have e : clear (reel (dark A) ((t+(5*p i+3))/5)) ↔ clear (reel (dark B) ((t+(5*p i+3))/5)) :=
      same_lamp _ _ (by have := pos i;omega)
    change printBit (stream (reel (dark A)) _) = printBit (stream (reel (dark B)) _)
    simp only [stream,flag,e,q]
  obtain ⟨k,a,l,u⟩ := active_ink z
  have v : i ≤ k := by
    by_contra! e
    have := expands.monotone (show k+1 ≤ i from e)
    omega
  have p' := expands.monotone v
  have g : (t+(5*p i+3))%5 = 3 := by
    by_contra e
    apply b
    rw [screen,screen,nextBit,Orbit.evaluate,Orbit.evaluate]
    have r : clear (reel (dark A) ((t+(5*p i+3))/5)) ↔ clear (reel (dark B) ((t+(5*p i+3))/5)) :=
      same_lamp _ _ (by have := pos i;omega)
    change printBit (stream (reel (dark A)) _) = printBit (stream (reel (dark B)) _)
    simp only [stream,flag,r,if_neg e]
  exact ⟨k,⟨by omega,by omega⟩,u⟩
end
end Lens

#print axioms Lens.active_reel
#print axioms Lens.extra_room
#print axioms Lens.active_ink
#print axioms Lens.one_window
#print axioms Lens.active_tape
#print axioms Lens.active_screen
