import RetainedCopies
/-! A single compact set of positions from the same clock phase, recorded by shrinking finite return conditions. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] {T p q r : X → X} {x y z : X} {U V K J : Set X} {n : ℕ}
variable [CompactSpace X] [T2Space X]
variable {A S B : Dates} {t m d : ℕ} {i j : ℕ × ℕ+}

def copyRange (T : X → X) (x : X) (A : Dates) :=
  closure {z | ∃ t ∈ A, 0 < t ∧ T^[t] x = z}

def copyCore (T : X → X) (x : X) (S : Dates) :=
  ⋂ i : ℕ × ℕ+, copyRange T x (copyOffsets S i)

def commonPhase (T : X → X) (x : X) :=
  {y : X | ∀ d : ℕ, 0 < d → y ∈ powerFibre T x d}

theorem copy_mono (b : A ⊆ B) : copyRange T x A ⊆ copyRange T x B := by
  apply closure_mono
  rintro _ ⟨t,g,e,rfl⟩
  exact ⟨t,b g,e,rfl⟩

theorem copy_directed (T : X → X) (x : X) (S : Dates) :
    Directed (· ⊇ ·) (fun i => copyRange T x (copyOffsets S i)) := by
  intro i j
  exact ⟨(max i.1 j.1,⟨i.2.val*j.2.val,Nat.mul_pos i.2.property j.2.property⟩),
    copy_mono (retained_below (le_max_left _ _) (dvd_mul_right _ _)),
    copy_mono (retained_below (le_max_right _ _) (dvd_mul_left _ _))⟩

theorem copy_nonempty (T : X → X) (x : X) (a : positive S) :
    (copyCore T x S).Nonempty := by
  apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    (copy_directed T x S) _ (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
  intro i
  obtain ⟨t,_,v,g⟩ := (retained_late a i).late 0
  exact ⟨_,subset_closure ⟨t,g,v,rfl⟩⟩

theorem copy_near (o : IsOpen V) (w : copyCore T x S ⊆ V) :
    ∃ i, copyRange T x (copyOffsets S i) ⊆ V := by
  by_contra! e
  let F (i) := copyRange T x (copyOffsets S i) ∩ Vᶜ
  have j : Directed (· ⊇ ·) F := by
    intro i l
    obtain ⟨k,s,t⟩ := copy_directed T x S i l
    exact ⟨k,inter_subset_inter s Subset.rfl,inter_subset_inter t Subset.rfl⟩
  have f (i) : (F i).Nonempty := by
    obtain ⟨y,r,q⟩ := not_subset.mp (e i)
    exact ⟨y,r,q⟩
  have h (i) : IsClosed (F i) := isClosed_closure.inter o.isClosed_compl
  obtain ⟨y,k⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F j f
    (fun _ => (h _).isCompact) h
  exact (mem_iInter.mp k (0,1)).2 (w (mem_iInter.mpr fun i => (mem_iInter.mp k i).1))

theorem copy_phase (T : X → X) (x : X) (S : Dates) : copyCore T x S ⊆ commonPhase T x := by
  intro y a d l
  apply (show copyRange T x (copyOffsets S (0,⟨d,l⟩)) ⊆ powerFibre T x d from ?_)
    (mem_iInter.mp a _)
  refine closure_mono ?_
  rintro _ ⟨t,b,_,rfl⟩
  exact ⟨t,b.1,rfl⟩

theorem copy_next (c : Continuous T) (a : t ∈ copyOffsets S i) :
    MapsTo T^[t] (copyCore T x S) (copyRange T x (copyOffsets S i)) := by
  have f : MapsTo T^[t] (copyRange T x (copyOffsets S (t+i.1,i.2)))
      (copyRange T x (copyOffsets S i)) := by
    apply MapsTo.closure _ (c.iterate _)
    rintro _ ⟨m,b,h,rfl⟩
    exact ⟨t+m,retained_sum a b,by omega,iterate_add_apply _ _ _ _⟩
  exact fun _ h => f (mem_iInter.mp h _)
end
end Lens

#print axioms Lens.copy_mono
#print axioms Lens.copy_directed
#print axioms Lens.copy_nonempty
#print axioms Lens.copy_near
#print axioms Lens.copy_phase
#print axioms Lens.copy_next
