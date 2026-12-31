import TwoTracks
/-! At every positive lit date of every setting, the screen is eventually constant. The compact set used for the two readings is entirely absent. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {α β : Reel}

theorem reset_ink (u : Tag) (v : 0 < t) (w : t < p k) :
    ink (reel u) (p k+t) = ink (reel stock) t := by
  rw [ink,ink,slot_shift (dvd_refl (p k)) v w,rank_inside v w (dvd_refl (p k)),
    Nat.add_sub_assoc (Nat.le_of_dvd v (rank_div t))]
  have e := neutral u (i:=t-p (rank t)) (k:=k) (by omega)
  rw [Nat.mul_one] at e
  rw [e]

theorem settles (A : Bank) (v : 0 < t) (w : t ≤ k) :
    screen (nextBit^[5*t] (beginTape A)) k = ink (reel stock) t := by
  have h : (beginTape A).val = stream (reel (dark A)) := rfl
  rw [screen,nextBit,Orbit.evaluate,h,show 5*t+(5*p k+3)=5*(p k+t)+3 by omega,
    read_bit _ _ (by decide : 3 < 5),reset_ink _ v (w.trans_lt (grows k))]
  simp only [flag,show ¬(3:ℕ)<2 by omega,if_neg,if_pos]
  exact congrFun (spells (fun _ => ink (reel stock) t)) 0

theorem active_forever (x y : Hue) (n : ℕ) :
    tracks x y (Nat.pair 2 n) ≠ tracks x y (Nat.pair 3 n) := by simp [tracks]

theorem never_seen {x : Tape} (a : x ∈ board) (d : 0 < t) (s : nextBit^[t] x ∈ torch) :
    screen (nextBit^[t] x) ∉ hiddenColours := by
  obtain ⟨A,rfl⟩ := a
  obtain ⟨i,rfl⟩ := no_extra (x:=beginTape A) (α:=reel (dark A)) rfl s
  have f : 0 < i := by omega
  rintro ⟨⟨b,c⟩,r⟩
  change tracks b c = _ at r
  exact active_forever b c i (by rw [r,settles A f (Nat.right_le_pair 2 i),
    settles A f (Nat.right_le_pair 3 i)])
end
end Lens

#print axioms Lens.reset_ink
#print axioms Lens.settles
#print axioms Lens.active_forever
#print axioms Lens.never_seen
