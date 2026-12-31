import ChoiceCarrier
/-! Put digit n at the position p n after each boundary of length p (n+1). These positions have exact rank n, so no two digits collide. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

def ink (x : Reel) (t : ℕ) : Digit :=
  if slot t then (x (t - p (rank t))).2.2 (rank t) else 0

theorem at_marker (u : p (k+1) ∣ t) :
    rank (t + p k) = k ∧ slot (t + p k) := by
  have d := dvd_add (dvd_trans (divides (Nat.le_succ _)) u) (dvd_refl (p k))
  have f : ¬p (k+1) ∣ t + p k := fun b => (expands (Nat.lt_succ_self k)).not_le
    (Nat.le_of_dvd (pos _) ((Nat.dvd_add_right u).mp b))
  have r := exact_rank d f
  exact ⟨r,by have := pos k;exact ⟨by omega,by rwa [r,Nat.add_sub_cancel]⟩⟩

theorem recorded_digit (x : Reel) (u : p (k+1) ∣ t) : ink x (t + p k) = (x t).2.2 k := by
  obtain ⟨a,b⟩ := at_marker u
  rw [ink,if_pos b,a,Nat.add_sub_cancel]

theorem slot_shift (h : p k ∣ t) (a : 0 < i) (b : i < p k) : slot (t+i) ↔ slot i := by
  have d := Nat.le_of_dvd a (rank_div i)
  have v := dvd_trans (divides (show rank i+1 ≤ k from rank_lt a b)) h
  rw [slot,slot,rank_inside a b h,Nat.add_sub_assoc d,Nat.dvd_add_right v]
  simp only [a,show 0 < t+i by omega,true_and]

theorem ink_shift (x : Reel) (h : p k ∣ t) (q : ¬slot t) (b : i < p k) :
    ink x (t+i) = ink (advance^[t] x) i := by
  by_cases a : i=0
  · simp [a,ink,q,show ¬slot 0 from fun e => (lt_irrefl _) e.1]
  have v := Nat.pos_of_ne_zero a
  rw [ink,ink,slot_shift h v b,rank_inside v b h,Nat.add_sub_assoc (Nat.le_of_dvd v (rank_div i)),shift]

theorem ink_cont (t : ℕ) : Continuous (fun x : Reel => ink x t) := by
  unfold ink
  by_cases q : slot t
  · simp only [if_pos q]
    exact (continuous_apply _).comp (continuous_apply _).snd.snd
  · simp only [if_neg q];exact continuous_const

theorem ink_fit {x y : Reel} (e : fit k x y) (b : i < k) : ink x i = ink y i := by
  by_cases q : slot i
  · have d := rank_lt q.1 (b.trans (grows k))
    have h := e (i - p (rank i)) (by omega)
    rw [ink,ink,if_pos q,if_pos q]
    exact congrFun (congrArg (fun z : Bool × Digit × Chips k => z.2.2) h) ⟨rank i,d⟩
  · simp only [ink,if_neg q]
end
end Lens

#print axioms Lens.at_marker
#print axioms Lens.recorded_digit
#print axioms Lens.slot_shift
#print axioms Lens.ink_shift
#print axioms Lens.ink_cont
#print axioms Lens.ink_fit
