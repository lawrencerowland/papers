import LensMaximum
/-! At a remainder used by the witness its repetitions have the same rank. The neutral and check blocks together force unbounded valid selections. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {W : Dates} {R : ℕ → Set (Chips n)}
variable {C : Finset (Chips n)} {d : Chips n}

theorem hit_grid (h : supported A R W) (m : ℕ) : ∃ a ∈ W, 0 < a ∧ m ≤ rank a := by
  obtain ⟨t,p',d,e⟩ := (h.2.1 (p m) (pos _) 1).late 1
  have b := (e 0 Nat.zero_lt_one h.1).1
  rw [Nat.add_zero] at b
  exact ⟨t,b,p',rank_ge p' d⟩

theorem regular_rank (h : supported A R W) (p' : 0 < a) (v : a ∈ W) :
    Often (fun t => t ∈ W ∧ rank t = rank a) := by
  obtain ⟨l,g⟩ := h.2.1 (p (rank a+1)) (pos _) (a+1)
  refine ⟨l+a,fun n => ?_⟩
  obtain ⟨t,q,b,d,e⟩ := g n
  exact ⟨t+a,by omega,by omega,(e a (Nat.lt_succ_self _) v).1,keep_rank p' d⟩

theorem occupied (h : supported A R W) (m n : ℕ) :
    ∃ k ≥ n, ∃ i < p k, ∃ j < p k, p k*1+i ∈ W ∧ p k*2+j ∈ W ∧
      rank (p k*1+i) = rank (p k*2+j) ∧ m ≤ rank (p k*2+j) := by
  obtain ⟨a,w,q,y⟩ := hit_grid h m
  obtain ⟨l,g⟩ := regular_rank h q w
  let k := n+l
  have v : l < p k := (Nat.le_add_left _ _).trans_lt (grows _)
  have d (r : ℕ) : ∃ i < p k, p k*r+i ∈ W ∧ rank (p k*r+i) = rank a := by
    obtain ⟨t,b,e,h,s⟩ := g (p k*r)
    refine ⟨t-p k*r,by omega,?_⟩
    rw [Nat.add_sub_of_le b]
    exact ⟨h,s⟩
  obtain ⟨i,b,c,z⟩ := d 1
  obtain ⟨j,p',r,u⟩ := d 2
  exact ⟨k,Nat.le_add_right _ _,i,b,j,p',c,r,z.trans u.symm,u.symm ▸ y⟩

theorem keep_choosing (h : supported A R W) (e : ∀ t ∈ W, compatible R (lit B s z) f C t) :
    ∃ i, certified B s i := by
  apply decode_check
  intro m n
  obtain ⟨k,p',i,b,j,c,l,a,w,r⟩ := occupied h m n
  have pos1 : 0 < p k*1+i := by have := pos k;omega
  have pos2 : 0 < p k*2+j := by have := pos k;omega
  have y := (h.2.2 _ l pos1).1.2
  have y' := (h.2.2 _ a pos2).1.2
  have q := (e _ l).2.1.resolve_left pos1.ne'
  have q' := (e _ a).2.1.resolve_left pos2.ne'
  rw [neutral _ b] at y
  rw [audit _ c,check_dark,Pi.zero_apply,plain] at y'
  rw [neutral _ b,y,zero_add,w] at q
  rw [audit _ c,q,add_zero] at q'
  simp only [turn,y',zero_add] at q'
  exact ⟨k,p',_,r,q'⟩

end
end Lens

#print axioms Lens.hit_grid
#print axioms Lens.regular_rank
#print axioms Lens.occupied
#print axioms Lens.keep_choosing
