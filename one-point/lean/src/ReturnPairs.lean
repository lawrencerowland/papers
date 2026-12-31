import FixEachStart
import ScarceBoundary
import CompactApproach
/-! The positive pair orbit, its section at the witness and motion of every section. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
variable {T : X → X} {S : Y → Y} {x a : X} {y b : Y} {U V K : Set X} {W : Set Y}
variable {R D : Set (X × Y)} {p : Inside.Beta} {n : ℕ}

def pairTrace (T : X → X) (x : X) (S : Y → Y) (y : Y) :=
  closure {v : X × Y | ∃ n : ℕ, 0 < n ∧ (T^[n] x,S^[n] y) = v}

theorem pair_at (T : X → X) (x : X) (S : Y → Y) (y : Y) (h : 0 < n) :
    (T^[n] x,S^[n] y) ∈ pairTrace T x S y := subset_closure ⟨n,h,rfl⟩

theorem pair_move (c : Continuous T) (r : Continuous S) (n : ℕ)
    (h : (a,b) ∈ pairTrace T x S y) : (T^[n] a,S^[n] b) ∈ pairTrace T x S y := by
  let A := {v : X × Y | ∃ t : ℕ, 0 < t ∧ (T^[t] x,S^[t] y) = v}
  have e : MapsTo (fun z : X × Y => (T^[n] z.1,S^[n] z.2)) A A := by
    rintro _ ⟨t,u,rfl⟩
    exact ⟨n+t,by omega,by rw [iterate_add_apply,iterate_add_apply]⟩
  exact e.closure ((c.iterate n).prod_map (r.iterate n)) h

theorem pair_local (o : IsOpen W) (u : b ∈ W) (h : (a,b) ∈ pairTrace T x S y) :
    a ∈ Chorus.traceAt T x S y W := by
  apply mem_closure_iff.mpr
  intro P s l
  obtain ⟨_,v,t,q,rfl⟩ := mem_closure_iff.mp h _ (s.prod o) ⟨l,u⟩
  exact ⟨_,v.1,t,q,v.2,rfl⟩

theorem over_start : (a,y) ∈ pairTrace T x S y ↔ a ∈ Chorus.fibre T x S y := by
  refine ⟨fun h => mem_iInter.mpr fun i => pair_local i.property.1 i.property.2 h,?_⟩
  intro h
  apply mem_closure_iff.mpr
  intro P o v
  obtain ⟨A,B,s,l,u,w,e⟩ := isOpen_prod_iff.mp o a y v
  obtain ⟨_,j,t,q,i,rfl⟩ := mem_closure_iff.mp (mem_iInter.mp h ⟨B,l,w⟩) A s u
  exact ⟨(T^[t] x,S^[t] y),e ⟨j,i⟩,t,q,rfl⟩
end
end Lens

#print axioms Lens.pair_at
#print axioms Lens.pair_move
#print axioms Lens.pair_local
#print axioms Lens.over_start
