import PositiveCopies

/-! Overwrite one aligned block only when all required positive positions fit.
Every previously installed shorter copy survives, possibly at a new offset. -/
namespace Joint.Plan
noncomputable section
open Set Classical Blue

variable {S : Dates} (D : Plan S) {k l n a i : ℕ}

def update (k t : ℕ) :=
  if matchAt S (D.p k) (D.p k*(t/D.p k)) then t%D.p k else t

def level : ℕ → Bits
  | 0, t => decide (t ∈ S)
  | k+1, t => level k (D.update k t)

def result (t : ℕ) := D.level t t

theorem sound (k t : ℕ) (g : D.level k t = true) : t ∈ S := by
  induction k generalizing t with
  | zero => simpa only [level,decide_eq_true_eq] using g
  | succ k ih =>
    rw [level,update] at g
    split at g
    · rename_i u
      have e := u _ (Nat.mod_lt t (D.pos k)) (ih _ g)
      rwa [Nat.div_add_mod] at e
    · exact ih _ g

theorem stays (b : i < D.p k) : D.level (k+1) i = D.level k i := by
  rw [level,update,Nat.mod_eq_of_lt b,ite_self]

theorem stable (b : i < D.p k) (l' : k ≤ l) : D.level l i = D.level k i := by
  induction l, l' using Nat.le_induction with
  | base => rfl
  | succ l m ih => exact (D.stays (b.trans_le (D.strict.monotone m))).trans ih

theorem grow (n : ℕ) : n < D.p n := by
  induction n with
  | zero => exact D.pos 0
  | succ n ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (D.strict (Nat.lt_succ_self n))

theorem letter (b : i < D.p k) : D.result i = D.level k i := by
  rcases le_total k i with h|h
  · exact D.stable b h
  · exact (D.stable (D.grow i) h).symm

theorem mark (g : D.p k ∣ a) (w : matchAt S (D.p k) a) (b : i < D.p k) :
    D.level (k+1) (a+i) = D.level k i := by
  obtain ⟨r,rfl⟩ := g
  rw [level,update,Nat.mul_add_div (D.pos k),Nat.div_eq_of_lt b,Nat.add_zero,
    if_pos w,Nat.mul_add_mod,Nat.mod_eq_of_lt b]

theorem through (e : k ≤ l) : D.p k ∣ D.p l := by
  induction l, e using Nat.le_induction with
  | base => exact dvd_refl _
  | succ l _ ih => exact dvd_trans ih (D.divides l)

theorem one_block (e : k ≤ l) (d : D.p k ∣ a) :
    ∃ b, D.p k ∣ b ∧ ∀ i < D.p k, D.level (l+1) (a+i) = D.level l (b+i) := by
  let r := D.p l*(a/D.p l)
  have g : D.p k ∣ r := dvd_mul_of_dvd_left (D.through e) _
  have b : D.p k ∣ a%D.p l := by
    apply (Nat.dvd_add_right g).mp
    rwa [show r + a%D.p l = a from Nat.div_add_mod a _]
  have v := Nat.mod_lt a (D.pos l)
  have u := Nat.le_of_dvd (Nat.sub_pos_of_lt v) (Nat.dvd_sub v.le (D.through e) b)
  have f (i) (y : i < D.p k) : D.level (l+1) (a+i) = D.level l
      (if matchAt S (D.p l) r then a%D.p l+i else a+i) := by
    have t : a%D.p l+i < D.p l := by omega
    have h : a+i = D.p l*(a/D.p l)+(a%D.p l+i) := by rw [← Nat.add_assoc,Nat.div_add_mod]
    have c : (a+i)/D.p l = a/D.p l := by
      rw [h,Nat.mul_add_div (D.pos l),Nat.div_eq_of_lt t,Nat.add_zero]
    have m : (a+i)%D.p l = a%D.p l+i := by rw [h,Nat.mul_add_mod,Nat.mod_eq_of_lt t]
    rw [level,update,c,m]
  by_cases j : matchAt S (D.p l) r
  · exact ⟨_,b,fun i l' => by rw [f i l',if_pos j]⟩
  · exact ⟨_,d,fun i l' => by rw [f i l',if_neg j]⟩

theorem embedded (e : k+1 ≤ l) (d : D.p (k+1) ∣ a) :
    ∃ j, j+D.p k ≤ D.p (k+1) ∧ ∀ i < D.p k,
      D.level l (a+(j+i)) = D.level k i := by
  induction l, e using Nat.le_induction generalizing a with
  | base =>
    obtain ⟨r,u,v,w,m⟩ := D.copy k a
    refine ⟨r-a,by omega,fun i l => ?_⟩
    rw [← Nat.add_assoc,Nat.add_sub_of_le u,D.mark w m l]
  | succ l m ih =>
    obtain ⟨b,t,y⟩ := D.one_block m d
    obtain ⟨j,h,z⟩ := ih t
    exact ⟨j,h,fun i v => (y (j+i) (by omega)).trans (z i v)⟩

end
end Joint.Plan

#print axioms Joint.Plan.sound
#print axioms Joint.Plan.stays
#print axioms Joint.Plan.stable
#print axioms Joint.Plan.grow
#print axioms Joint.Plan.letter
#print axioms Joint.Plan.mark
#print axioms Joint.Plan.through
#print axioms Joint.Plan.one_block
#print axioms Joint.Plan.embedded
