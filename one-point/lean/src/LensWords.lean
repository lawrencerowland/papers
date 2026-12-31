import LensRank
/-! At level k a block carries a mask indexed by rank and one colour translation. Positions 1, 2, 3 and last are reserved in every parent. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

abbrev Frame := Bool × Digit × Hue
abbrev Reel := ℕ → Frame
abbrev Item := Tag × Hue × Hue

def turn (d : Digit) (g : Hue) (x : Frame) : Frame := (x.1,x.2.1+d,x.2.2+g)
def clear (x : Frame) := x.1 = true ∧ x.2.1 = 0

theorem turn_twice (a b : Digit) (f g : Hue) (x : Frame) :
    turn b g (turn a f x) = turn (a+b) (f+g) x := by simp [turn,add_assoc]
theorem plain (x : Frame) : turn 0 0 x = x := by simp [turn]

def listed (w : Listing k) : Item := (fill w.1,pad w.2.1,pad w.2.2)
def line (k n : ℕ) : Item :=
  listed ((Fintype.equivFin (Listing k)).symm ⟨n % size k,Nat.mod_lt n (size_pos k)⟩)

def child (k : ℕ) (u : Tag) (j : ℕ) : Item :=
  if j = 0 then (u,0,0)
  else if j = 1 then (stock,0,0)
  else if j = 2 then (stock,check u k,0)
  else if j = 3 then (stock,0,request u k)
  else if j = last k then (stock,0,probe u k)
  else line k (j-4)

theorem offers (w : Listing k) :
    ∃ j, 4 ≤ j ∧ j < last k ∧ ∀ u, child k u j = listed w := by
  let a := Fintype.equivFin (Listing k) w
  have b : a.val < size k := a.isLt
  have s := last_bound k
  have v : a.val+4 < last k := by omega
  refine ⟨a.val+4,by omega,v,fun u => ?_⟩
  rw [child,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg v.ne]
  rw [line,Nat.add_sub_cancel]
  have h : (⟨a.val % size k,Nat.mod_lt _ (size_pos k)⟩ : Fin (Fintype.card (Listing k))) = a :=
    Fin.ext (Nat.mod_eq_of_lt b)
  rw [h]
  exact congrArg listed ((Fintype.equivFin _).symm_apply_apply _)

def block : ℕ → Tag → Reel
  | 0,u => fun _ => (u.1,0,u.2.2.2)
  | k+1,u => fun i =>
      let b := child k u (i / p k)
      turn (b.2.1 (place k (i % p k))) b.2.2 (block k b.1 (i % p k))

theorem read (u : Tag) (j : ℕ) (b : i < p k) :
    block (k+1) u (p k*j+i) =
    turn ((child k u j).2.1 (place k i)) (child k u j).2.2 (block k (child k u j).1 i) := by
  rw [block]
  dsimp only
  rw [Nat.mul_add_div (pos k),Nat.div_eq_of_lt b,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt b]

theorem starting (u : Tag) (b : i < p k) : block (k+1) u i = block k u i := by
  simpa [child,plain] using read u 0 b

def reel (u : Tag) : Reel := fun i => block i u i

theorem growing (u : Tag) (d : k ≤ l) (b : i < p k) : block l u i = block k u i := by
  induction l,d using Nat.le_induction with
  | base => exact rfl
  | succ l e ih => rw [starting u (b.trans_le (expands.monotone e)),ih]

theorem early (u : Tag) (b : i < p k) : reel u i = block k u i := by
  rw [reel]
  rcases le_total k i with h|h
  · exact growing _ h b
  · exact (growing _ h (grows i)).symm

theorem at_zero (u : Tag) : reel u 0 = (u.1,0,u.2.2.2) := by rw [reel,block]

theorem at_slot (u : Tag) (q : j ≤ last k) (b : i < p k) :
    reel u (p k*j+i) =
    turn ((child k u j).2.1 (place k i)) (child k u j).2.2 (reel (child k u j).1 i) := by
  rw [early u (show p k*j+i < p (k+1) by have := room q;omega),read _ _ b,early _ b]

end
end Lens

#print axioms Lens.turn_twice
#print axioms Lens.plain
#print axioms Lens.offers
#print axioms Lens.read
#print axioms Lens.starting
#print axioms Lens.growing
#print axioms Lens.early
#print axioms Lens.at_zero
#print axioms Lens.at_slot
