import LocalTranslates
/-! At positive frame dates, all colours have the same local return topology. This can fail at the initial cut. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable [Layout] {k l i j a b r n m t : ℕ} {z g h : Hue} {s : Word} {A B : Bank}
variable {u v : Tag} {K U V : Set Tape} {x y : Tape} {P : Inside.Beta} {L : Set Inside.Beta}

def alongDays (x : Tape) (D : Dates) := closure ((fun i : ℕ => nextBit^[i] x) '' D)

theorem hit_congruent (h : x ∈ alignedStarts) (e : t < clockSize k)
    (d : nextBit^[clockSize k - t] (nextBit^[n] x) ∈ cut k) :
    ∃ r, p k ∣ r ∧ n = 5*r+t := by
  rw [←iterate_add_apply,read_cut h] at d
  obtain ⟨u,l⟩ := d
  cases u with
  | zero => simp only [mul_zero] at l;omega
  | succ u =>
    rw [Nat.mul_succ] at l
    refine ⟨p k*u,dvd_mul_right _ _,?_⟩
    rw [←mul_assoc]
    change n = clockSize k*u+t
    omega

theorem translate_closure (A : Bank) (s : Word) (z g h : Hue) {D : Dates}
    (q : 5 ≤ t) (b : nextBit^[t] (litTape A s z g) ∈ alongDays (litTape A s z g) D) :
    nextBit^[t] (litTape A s z h) ∈ alongDays (litTape A s z h) D := by
  apply mem_closure_iff.mpr
  intro O o a
  obtain ⟨n,w⟩ := Orbit.neighbourhood o a
  let k := t+n+1
  let m := clockSize k-t
  let x := litTape A s z g
  have r := grows k
  have e : t < clockSize k := by rw [clockSize];dsimp [k] at *;omega
  let V : Set Tape := (nextBit^[m] ⁻¹' cut k) ∩
    (Subtype.val ⁻¹' PiNat.cylinder (nextBit^[t] x).val n)
  have f : IsOpen V := ((exact_cut _).2.preimage (continuous_next.iterate _)).inter
    ((PiNat.isOpen_cylinder _ _ _).preimage continuous_subtype_val)
  have l : nextBit^[t] x ∈ V := by
    refine ⟨?_,PiNat.self_mem_cylinder _ _⟩
    change nextBit^[clockSize k-t] (nextBit^[t] (litTape A s z g)) ∈ cut k
    rw [←iterate_add_apply,Nat.sub_add_cancel e.le,read_cut (lit_aligned _ _ _ _)]
  obtain ⟨_,⟨d,u⟩,v,j,rfl⟩ := mem_closure_iff.mp b _ f l
  obtain ⟨i,l,rfl⟩ := hit_congruent (lit_aligned A s z g) e (n:=v) d
  refine ⟨_,w _ (fun j' l' => translate_reading A s z g h l ?_ ?_ (u j' l')),
    5*i+t,j,rfl⟩
  · dsimp [k] at *; omega
  · omega

theorem exterior_days {U : Set Tape} (c : interior (closure U) ⊆ U)
    (w : nextBit^[t] x ∉ U) :
    nextBit^[t] x ∈ alongDays x {n | 5 ≤ n ∧ nextBit^[n] x ∉ closure U} := by
  have a : nextBit^[t] x ∈ closure (closure U)ᶜ := by
    rw [closure_compl]
    exact fun b => w (c b)
  apply mem_closure_iff.mpr
  intro V o h
  obtain ⟨y,d,b⟩ := mem_closure_iff.mp a V o h
  obtain ⟨n,r,_,u,v⟩ :=
    (bounded tape_minimal continuous_next x (o.inter isClosed_closure.isOpen_compl)
      (show (V ∩ (closure U)ᶜ).Nonempty from ⟨y,d,b⟩)).late 5
  exact ⟨_,u,n,⟨r,v⟩,rfl⟩

theorem translated_inside (A : Bank) (s : Word) (z g h : Hue) {D : Dates}
    (c : interior (closure U) ⊆ U) (q : 5 ≤ t)
    (w : nextBit^[t] (litTape A s z g) ∈ interior (alongDays (litTape A s z g) D))
    (e : ∀ n ∈ D, nextBit^[n] (litTape A s z h) ∈ closure U) :
    nextBit^[t] (litTape A s z h) ∈ U := by
  by_contra l
  have b := translate_closure A s z h g q (exterior_days c l)
  obtain ⟨_,a,n,⟨r,d⟩,rfl⟩ := mem_closure_iff.mp b _ isOpen_interior w
  have u := translate_closure A s z g h r (interior_subset a)
  apply d
  refine (closure_minimal ?_ isClosed_closure) u
  rintro _ ⟨j,k,rfl⟩
  exact e _ k

end
end Lens

#print axioms Lens.hit_congruent
#print axioms Lens.translate_closure
#print axioms Lens.exterior_days
#print axioms Lens.translated_inside
