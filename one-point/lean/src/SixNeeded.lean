import MixedRows
/-! The four displaced marks and the start occupy five places. Uniform recurrence forces a sixth. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T : X → X} {x y z a b j k : X} {U K : Set X}
variable {p q r : Inside.Beta} {L R : Set Inside.Beta}

theorem offset_fixed (c : Continuous T) (v : Inside.minimalLeft L) (l : p ∈ L)
    (g : travel T p x = x) (y₀ : y ∈ offsetMarks T x) : travel T p y ≠ y := by
  intro a
  obtain ⟨j,q,e,rfl⟩ := y₀
  exact j (fixed_apart c v l g a ⟨_,travel_in T q,(congrFun (travel_idem c e) x).symm⟩).symm

theorem sixth_mark (c : Continuous T) (m : Minimal T) (w : splitImage T x U a b) :
    ∃ y, y ≠ x ∧ y ∉ offsetMarks T x ∧ ∀ d : ℕ, 0 < d → y ∈ powerFibre T x d := by
  obtain ⟨q,⟨L,v,l⟩,_,f,g⟩ := w.2.2.2.2
  obtain ⟨p,i,e,r⟩ := fixed_in_each c m x v
  refine ⟨travel T p a,fun s => ?_,fun y => offset_fixed c v i r y
    (congrFun (travel_idem c e) a),?_⟩
  · have z : a = b := calc
      a = travel T q a := g.symm
      _ = travel T (q+p) a := by rw [Inside.right_unit v i e l]
      _ = b := by rw [travel_add c,comp_apply,s,f]
    exact w.2.1 (z ▸ w.1)
  intro d h
  obtain ⟨j,t,u⟩ := w.2.2.1.2
  exact power_incl c (u ▸ travel_power t h T x) (travel_power e h T a)

theorem row_count (w : splitImage T x U a b) (v : splitImage T x U j k)
    (r : a ≠ j) (s : b ≠ k) :
    ∃ J : Finset X, (J : Set X) ⊆ offsetMarks T x ∧ J.card = 4 := by
  have aj : a ≠ k := fun e => v.2.1 (e ▸ w.1)
  have ab : a ≠ b := fun e => w.2.1 (e ▸ w.1)
  have bj : b ≠ j := fun e => w.2.1 (e.symm ▸ v.1)
  have jk : j ≠ k := fun e => v.2.1 (e ▸ v.1)
  refine ⟨{a,b,j,k},?_,?_⟩
  · simpa only [Finset.coe_insert,Finset.coe_singleton,insert_subset_iff,singleton_subset_iff]
      using And.intro w.2.2.1 (And.intro w.2.2.2.1 (And.intro v.2.2.1 v.2.2.2.1))
  rw [Finset.card_insert_of_not_mem (by simp [ab,r,aj]),
    Finset.card_insert_of_not_mem (by simp [bj,s]),
    Finset.card_insert_of_not_mem (by simp [jk]),Finset.card_singleton]

variable {w : Word} {d : ℕ}

theorem gap_width (a : gridWidth w d)
    (h : Inside.Strong (positiveDates (days w))) (u : days w ∉ central) :
    5 ≤ d ∧ (Uniform w → 6 ≤ d) := by
  have g := mt (grid_answer a).mp u
  rw [words_days] at h g
  obtain ⟨y,z,j,k,p,q,t,b⟩ := two_rows (Orbit.cont w) (words_clopen w) h g
  obtain ⟨J,v,n⟩ := row_count p q t b
  have e : (↑J : Set _) ⊆ allPowers w := by
    intro x r m l
    obtain ⟨i,f,rfl⟩ := (v r).2
    exact travel_power f l _ _
  have y₀ : Orbit.start w ∉ J := fun r => (v r).1 rfl
  have i : (↑(insert (Orbit.start w) J) : Set _) ⊆ allPowers w := by
    rw [Finset.coe_insert]
    exact insert_subset (powers_start w) e
  have l := small_sample a i
  rw [Finset.card_insert_of_not_mem y₀,n] at l
  refine ⟨l,fun m => ?_⟩
  obtain ⟨x,r,s,u⟩ := sixth_mark (Orbit.cont w) (Orbit.minimal m) p
  have f : x ∉ insert (Orbit.start w) J := fun z =>
    (Finset.mem_insert.mp z).elim r (fun k => s (v k))
  have z : (↑(insert x (insert (Orbit.start w) J)) : Set _) ⊆ allPowers w := by
    rw [Finset.coe_insert]
    exact insert_subset u i
  have k := small_sample a z
  rwa [Finset.card_insert_of_not_mem f,Finset.card_insert_of_not_mem y₀,n] at k

theorem gap_states {Q : Type} [Fintype Q] {D : Reader Q} {q : Q} {o : Q → Bool}
    (a : firstState D q)
    (h : Inside.Strong (positiveDates (days (readerWord D q o))))
    (u : days (readerWord D q o) ∉ central) :
    5 ≤ Fintype.card Q ∧ (Uniform (readerWord D q o) → 6 ≤ Fintype.card Q) :=
  gap_width (reader_width a o) h u

end
end Lens

#print axioms Lens.offset_fixed
#print axioms Lens.sixth_mark
#print axioms Lens.row_count
#print axioms Lens.gap_width
#print axioms Lens.gap_states
