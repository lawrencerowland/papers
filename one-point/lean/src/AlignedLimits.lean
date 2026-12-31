import InspectionsAndPrice
import SmallRecord
/-! Bound the common power component by the number of distinct blocks along a grid. The grid may be chosen separately for each length. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
open Blue.Orbit
variable {w : Word} {n m d k b t i : ℕ} {p : Inside.Beta} {R : Set Inside.Beta}
variable {s : Finset (Orbit.Phase w)} {K U : Set (Orbit.Phase w)}

def gridWidth (w : Word) (d : ℕ) :=
  ∀ n : ℕ, ∃ m > 0, ∃ v : Fin d → Word, ∀ k : ℕ, ∃ j : Fin d,
    ∀ i < n, w (m*k+i) = v j i

def allPowers (w : Word) := {y | ∀ m : ℕ, 0 < m → y ∈ powerFibre Orbit.step (Orbit.start w) m}

def onLamp (w : Word) := {y : Phase w | y.val 0 = true}

theorem words_clopen (w : Word) : IsClopen (onLamp w) :=
  (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply 0).comp continuous_subtype_val)

theorem words_days (w : Word) : days w = Diary Orbit.step (Orbit.start w) (onLamp w) := by
  ext t
  simp only [days,Diary,onLamp,mem_setOf_eq,evaluate,Nat.add_zero,Orbit.start]

theorem all_in_grid (a : gridWidth w d) (n : ℕ) :
    ∃ v : Fin d → Word, ∀ y ∈ allPowers w, ∃ j : Fin d, ∀ i < n, y.val i = v j i := by
  obtain ⟨m,h,v,e⟩ := a n
  refine ⟨v,fun y z => ?_⟩
  obtain ⟨_,l,t,⟨k,rfl⟩,rfl⟩ := mem_closure_iff.mp (z m h)
    (Subtype.val ⁻¹' PiNat.cylinder y.val n)
    ((PiNat.isOpen_cylinder _ _ _).preimage continuous_subtype_val)
    (PiNat.self_mem_cylinder _ _)
  obtain ⟨j,b⟩ := e k
  refine ⟨j,fun i u => (l _ u).symm.trans ?_⟩
  rw [evaluate]
  exact b i u

theorem small_sample (a : gridWidth w d) (c : ↑s ⊆ allPowers w) : s.card ≤ d := by
  have u (i : s × s) : ∃ n, i.1.val.val n = i.2.val.val n → i.1 = i.2 := by
    by_contra! f
    exact (f 0).2 (Subtype.ext (Subtype.ext (funext fun n => (f n).1)))
  choose m b using u
  obtain ⟨n,l⟩ := (finite_range m).bddAbove
  obtain ⟨v,h⟩ := all_in_grid a (n+1)
  choose j r using fun y : s => h y.val (c y.property)
  have g : Injective j := by
    intro x y e
    have z : m (x,y) < n+1 := Nat.lt_succ_of_le (l (mem_range_self _))
    apply b (x,y)
    rw [r x _ z,r y _ z,e]
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective j g

theorem grid_finite (a : gridWidth w d) : (allPowers w).Finite := by
  by_contra v
  obtain ⟨s,h,e⟩ := Set.Infinite.exists_subset_card_eq v (d+1)
  have l := small_sample a h
  omega
end
end Lens

#print axioms Lens.words_clopen
#print axioms Lens.words_days
#print axioms Lens.all_in_grid
#print axioms Lens.small_sample
#print axioms Lens.grid_finite
