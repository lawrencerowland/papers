import PairCriterion
/-! On a one-sided tape, proximality means arbitrarily long unbroken stretches of agreement at the same positions. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}
variable {r : ℕ → ℕ} {I J : Dates}

def samePart (x y : Tape) (n t : ℕ) :=
  ∀ i < n, x.val (t+i) = y.val (t+i)

theorem tape_meet : meetAt nextBit x y ↔ ∀ n, ∃ t, samePart x y n t := by
  let D (n : ℕ) := ⋂ i ∈ Finset.range n, {p : Tape → Tape | (p x).val i = (p y).val i}
  have a (i : ℕ) : IsClopen {p : Tape → Tape | (p x).val i = (p y).val i} := by
    let f := fun p : Tape → Tape => ((p x).val i,(p y).val i)
    have c (x : Tape) : Continuous (fun p : Tape → Tape => (p x).val i) :=
      (continuous_apply _).comp (continuous_subtype_val.comp (continuous_apply _))
    have l : Continuous f := (c x).prod_mk (c y)
    let S := {q : Bool × Bool | q.1 = q.2}
    exact ⟨(isClosed_discrete S).preimage l,(isOpen_discrete S).preimage l⟩
  have e {t n : ℕ} : nextBit^[t] ∈ D n ↔ samePart x y n t := by
    simp only [D,mem_iInter,Finset.mem_range,mem_setOf_eq,nextBit,Orbit.evaluate,samePart]
  constructor
  · rintro ⟨p,b,v⟩ n
    have d : p ∈ D n := mem_iInter₂.mpr fun i _ => by simp only [mem_setOf_eq,v]
    obtain ⟨_,m,t,rfl⟩ := mem_closure_iff.mp b (D n)
      (isOpen_biInter_finset fun i _ => (a i).2) d
    exact ⟨t,e.mp m⟩
  · intro b
    have d (n) : IsClosed (D n) := isClosed_biInter (fun i _ => (a i).1)
    have f (F : Finset ℕ) : (envelope nextBit ∩ ⋂ n ∈ F, D n).Nonempty := by
      obtain ⟨t,v⟩ := b (F.sup id)
      refine ⟨_,time_in _ t,mem_iInter₂.mpr fun n l => e.mpr fun i j => ?_⟩
      exact v i (j.trans_le (Finset.le_sup (f:=id) l))
    obtain ⟨p,u,v⟩ := (envelope_compact nextBit).inter_iInter_nonempty D d f
    exact ⟨p,u,Subtype.ext (funext fun i => mem_iInter₂.mp (mem_iInter.mp v (i+1))
      i (Finset.mem_range.mpr (Nat.lt_succ_self _)))⟩

theorem separated_bits {x y : Tape} (b : meetAt nextBit x y)
    (a : Often (fun t => x.val t ≠ y.val t)) : False := by
  obtain ⟨m,q⟩ := a
  obtain ⟨t,w⟩ := tape_meet.mp b (m+1)
  obtain ⟨r,u,v,p⟩ := q t
  have d := w (r-t) (by omega)
  rw [Nat.add_sub_of_le u] at d
  exact p d
end
end Lens

#print axioms Lens.tape_meet
#print axioms Lens.separated_bits
