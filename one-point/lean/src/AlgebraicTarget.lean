import EveryOpenTarget

/-! Separate verification against the algebraic condition (f) in
Bergelson, Hindman and Strauss, Theorem 2.9. -/
namespace Inside.RightSide
noncomputable section
open Set Function Filter Classical
attribute [local instance] Ultrafilter.addSemigroup

variable {p : Beta} {L M : Set Beta}

theorem fix_right (l : minimalLeft L) (h : p ∈ L) (m : minimalLeft M) :
    ∃ q ∈ M, q+q=q ∧ q+p=p := by
  have y : leftIdeal ((· + p) '' M) := by
    obtain ⟨v,s⟩ := m.1.1
    refine ⟨⟨_,v,s,rfl⟩,?_⟩
    rintro r _ ⟨q,v,rfl⟩
    exact ⟨r+q,m.1.2 _ _ v,add_assoc _ _ _⟩
  have w : (· + p) '' M = L :=
    l.2 _ y (Set.image_subset_iff.mpr fun q _ => l.1.2 q p h)
  let F := M ∩ {q : Beta | q+p=p}
  have b : F.Nonempty := by
    obtain ⟨q,v,d⟩ := show p ∈ (· + p) '' M from w.symm ▸ h
    exact ⟨q,v,d⟩
  have c : IsClosed F := (left_closed m).inter
    (isClosed_eq (Ultrafilter.continuous_add_left p) continuous_const)
  have a : ∀ r ∈ F, ∀ q ∈ F, r+q ∈ F := by
    rintro r ⟨_,v⟩ q ⟨u,g⟩
    change q+p=p at g
    exact ⟨m.1.2 _ _ u,show r+q+p=p by rw [add_assoc,g];exact v⟩
  obtain ⟨q,⟨s,t⟩,e⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left F b c.isCompact a
  exact ⟨q,s,e,t⟩

def runsFor (a : ℕ+) : Days := {t | ∃ k, slot k t.val ∧ modulus k=a.val+1}

theorem long_run (a : ℕ+) : Thick (runsFor a) := by
  apply intervals_iff.mp
  intro d n
  obtain ⟨k,b,q⟩ := for_day a.pos (n+d+1)
  have v : 0 < k := by omega
  have w : k ≤ k*k := Nat.le_mul_of_pos_left _ v
  exact ⟨k*k,by omega,fun _ h g => ⟨k,⟨h,by omega⟩,q⟩⟩

theorem obstructs (l : minimalLeft L) (h : p ∈ L) (a : ℕ+) :
    ∃ x : Beta, x+p=pure a+p ∧ chosen ∈ x := by
  obtain ⟨M,m,b⟩ := along_one (long_run a)
  obtain ⟨q,v,e,w⟩ := fix_right l h m
  refine ⟨pure a+q,by rw [add_assoc,w],?_⟩
  have d : runsFor a ∈ pure a+q := b _ (m.1.2 _ _ v)
  have f : {t : ℕ+ | a.val+1 ∣ t.val+1} ∈ pure a+q := by
    apply convention.mpr
    apply Ultrafilter.mem_pure.mpr
    apply Filter.mem_of_superset (divisibility e (Nat.succ_pos a.val))
    intro t u
    change a.val+1 ∣ a.val+t.val+1
    rw [Nat.add_right_comm]
    exact dvd_add dvd_rfl u
  apply Filter.mem_of_superset (inter_mem d f)
  rintro t ⟨⟨k,s,r⟩,z⟩
  exact ⟨k,s,by rw [r];exact z⟩

def via_f (A : Days) :=
  ∃ S ⊆ A, ∃ M, minimalLeft M ∧ ∃ p ∈ M, p+p=p ∧ S ∈ p ∧
    ∀ a ∈ S, ∀ x : Beta, pure a+p=x+p → S ∈ x

theorem fails_f : ¬via_f chosenᶜ := by
  rintro ⟨S,u,L,l,p,h,_,v,b⟩
  obtain ⟨a,y⟩ := Filter.nonempty_of_mem v
  obtain ⟨x,g,r⟩ := obstructs l h a
  obtain ⟨t,e,w⟩ := Filter.nonempty_of_mem (inter_mem r (b a y x g.symm))
  exact u w e

end
end Inside.RightSide

#print axioms Inside.RightSide.fix_right
#print axioms Inside.RightSide.long_run
#print axioms Inside.RightSide.obstructs
#print axioms Inside.RightSide.fails_f
