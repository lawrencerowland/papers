import LensPeriods
/-! A positive date retains its rank when translated by a multiple of a sufficiently large period. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

theorem fails (t : ℕ) : ∃ k, t = 0 ∨ ¬p (k+1) ∣ t := by
  refine ⟨t,or_iff_not_imp_left.mpr fun h a => ?_⟩
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) a
  have := grows (t+1)
  omega

def rank (i : ℕ) := Nat.find (fails i)
def place (k i : ℕ) := if i = 0 then k else rank i

theorem high (d : 0 < i) : ¬p (rank i + 1) ∣ i :=
  (Nat.find_spec (fails i)).resolve_left d.ne'

theorem maximal (h : ¬p (k+1) ∣ i) : rank i ≤ k := Nat.find_min' (fails i) (Or.inr h)

theorem rank_ge (d : 0 < i) (h : p k ∣ i) : k ≤ rank i :=
  le_of_not_gt (fun e => high d (dvd_trans (divides e) h))

theorem rank_div (i : ℕ) : p (rank i) ∣ i := by
  cases w : rank i with
  | zero => exact one_dvd _
  | succ k =>
    by_contra h
    have := maximal (i:=i) (k:=k) h
    omega

theorem rank_lt (d : 0 < i) (b : i < p k) : rank i < k :=
  lt_of_not_ge fun h => b.not_le (Nat.le_of_dvd d (dvd_trans (divides h) (rank_div i)))

theorem keep_rank (d : 0 < i) (h : p (rank i+1) ∣ t) : rank (t+i) = rank i := by
  apply le_antisymm
  · exact maximal fun w => high d ((Nat.dvd_add_right h).mp w)
  · exact rank_ge (by omega) (dvd_add (dvd_trans (divides (Nat.le_succ _)) h) (rank_div i))

theorem rank_inside (d : 0 < i) (b : i < p k) (h : p k ∣ t) : rank (t+i) = rank i :=
  keep_rank d (dvd_trans (divides (rank_lt d b)) h)

theorem place_le (b : i < p k) : place k i ≤ k := by
  rw [place]
  split
  · exact le_rfl
  · next e => exact (rank_lt (Nat.pos_of_ne_zero e) b).le

theorem slot_rank (q : 0 < j) (v : j ≤ last k) (b : i < p k) :
    rank (p k*j+i) = place k i := by
  by_cases w : i=0
  · subst i
    rw [place,if_pos rfl,Nat.add_zero]
    have r := Nat.mul_pos (pos k) q
    have h := room v
    have := pos k
    exact le_antisymm (maximal fun d => by have := Nat.le_of_dvd r d;omega)
      (rank_ge r (Nat.dvd_mul_right _ _))
  · rw [place,if_neg w]
    exact rank_inside (Nat.pos_of_ne_zero w) b (Nat.dvd_mul_right _ _)

def submask (f : Hue) (k j : ℕ) : Hue := fun r =>
  if j = 0 ∧ r = k then f (k+1) else f r

theorem inside_mask (f : Hue) (v : j ≤ last k) (b : i < p k) :
    f (place (k+1) (p k*j+i)) = submask f k j (place k i) := by
  by_cases e : j=0
  · subst j
    by_cases w : i=0
    · simp [w,place,submask]
    · simp [place,submask,w,(rank_lt (Nat.pos_of_ne_zero w) b).ne]
  · have p' := Nat.mul_pos (pos k) (Nat.pos_of_ne_zero e)
    rw [place,if_neg (show p k*j+i ≠ 0 by omega),slot_rank (Nat.pos_of_ne_zero e) v b]
    simp [submask,e]

end
end Lens

#print axioms Lens.fails
#print axioms Lens.high
#print axioms Lens.maximal
#print axioms Lens.rank_ge
#print axioms Lens.rank_div
#print axioms Lens.rank_lt
#print axioms Lens.keep_rank
#print axioms Lens.rank_inside
#print axioms Lens.place_le
#print axioms Lens.slot_rank
#print axioms Lens.inside_mask
