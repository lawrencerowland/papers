import WordAction
/-! A compact-cover proof, adapted from Visits in our return calendar
archive. The action need not be invertible or the space metrizable. -/
namespace Inside.RightSide
noncomputable section
open Set Function Filter Classical
attribute [local instance] Ultrafilter.addSemigroup

def Minimal {X : Type*} [TopologicalSpace X] (T : X → X) :=
  ∀ x U, IsOpen U → U.Nonempty → ∃ i : ℕ, 0 < i ∧ T^[i] x ∈ U


def Often (P : ℕ → Prop) := ∃ h, ∀ a : ℕ, ∃ t, a ≤ t ∧ t ≤ a + h ∧ P t

variable {E : Type*} [TopologicalSpace E] [CompactSpace E] {T : E → E} {x : E} {U : Set E}

theorem bounded (a : Minimal T) (c : Continuous T) (x : E) (o : IsOpen U) (v : U.Nonempty) :
    Often (fun t => 0 < t ∧ T^[t] x ∈ U) := by
  let V := fun t : ℕ => T^[t+1] ⁻¹' U
  have p : ∀ i, IsOpen (V i) := fun i => o.preimage (c.iterate (i+1))
  have l : univ ⊆ ⋃ i, V i := by
    intro y _
    obtain ⟨i,h,f⟩ := a y U o v
    refine mem_iUnion.mpr ⟨i-1,?_⟩
    change T^[i-1+1] y ∈ U
    rwa [Nat.sub_add_cancel h]
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover V p l
  refine ⟨s.sup id+1,fun n => ?_⟩
  obtain ⟨i,b,d⟩ := mem_iUnion₂.mp (h (mem_univ (T^[n] x)))
  have e : i ≤ s.sup id := Finset.le_sup (f:=id) b
  exact ⟨i+1+n,by omega,by omega,by omega, by rw [iterate_add_apply]; exact d⟩

/-- Choose one return in each residue class that occurs. Any common
return of that finite list permutes the available residues. The proof
iterates addition until the residue is zero, avoiding any invertibility
assumption on T. -/
theorem in_power (a : Minimal T) (c : Continuous T) (o : IsOpen U) (v : x ∈ U)
    (d : ℕ) (hd : 0 < d) :
    Often (fun t => 0 < t ∧ d ∣ t ∧ T^[t] x ∈ U) := by
  classical
  let P (r : ℕ) := ∃ i : ℕ, T^[i] x ∈ U ∧ i % d = r
  let A := (Finset.range d).filter P
  have choose_r : ∀ r, ∃ i : ℕ, r ∈ A → T^[i] x ∈ U ∧ i % d = r := by
    intro r
    by_cases h : r ∈ A
    · obtain ⟨i,b⟩ := (Finset.mem_filter.mp h).2
      exact ⟨i,fun _ => b⟩
    · exact ⟨0,fun s => (h s).elim⟩
  choose f p using choose_r
  let V := ⋂ r ∈ A, T^[f r] ⁻¹' U
  have q : IsOpen V := isOpen_biInter_finset (fun i _ => o.preimage (c.iterate (f i)))
  have y : x ∈ V := mem_iInter₂.mpr (fun i s => (p i s).1)
  obtain ⟨g,w⟩ := bounded a c x q ⟨x,y⟩
  refine ⟨g + A.sup f,fun n => ?_⟩
  obtain ⟨t,l,h,u,z⟩ := w n
  have step {r : ℕ} (b : r ∈ A) : T^[f r + t] x ∈ U := by
    rw [iterate_add_apply]
    exact mem_iInter₂.mp z r b
  have modval {j : ℕ} (b : j*t % d ∈ A) :
      (f (j*t % d) + t) % d = ((j+1)*t) % d := by
    rw [Nat.succ_mul,Nat.add_mod,Nat.add_mod (j*t) t,(p _ b).2]
  have closed : ∀ j : ℕ, j*t % d ∈ A := by
    intro j
    induction j with
    | zero =>
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd),0,v,by simp⟩
    | succ j ih =>
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd),_,step ih,modval ih⟩
  have b := closed (d-1)
  have bound := Finset.le_sup (f:=f) b
  refine ⟨f ((d-1)*t%d)+t,by omega,by omega,by omega,?_,step b⟩
  rw [Nat.dvd_iff_mod_eq_zero,modval b,Nat.sub_add_cancel hd,Nat.mul_mod_right]


end
end Inside.RightSide

#print axioms Inside.RightSide.bounded
#print axioms Inside.RightSide.in_power
