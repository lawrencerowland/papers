import ReadAlbum
import HowMany
/-! Only the distinguished graph can have a clique. A branch describing H carries the initial state using an exact copy of the closure of its values. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set State} {W : Dates} {D : Set Hue}

def deposit (G : Graph) : Bank := fun i => if i = vault then G else fun _ _ => false

theorem deposited (G : Graph) : deposit G vault = G := if_pos rfl
theorem deposit_cont : Continuous deposit := by
  refine continuous_pi fun i => ?_
  by_cases a : i = vault
  · simp only [deposit,if_pos a];exact continuous_id
  · simp only [deposit,if_neg a];exact continuous_const

theorem exceptional {G : Graph} (v : HasClique (deposit G i)) : i = vault := by
  by_contra e
  simp only [deposit,if_neg e] at v
  exact blank v

def spanOf (H : Album) := closure (range H)
theorem begins (H : Album) (i : ℕ) : H i ∈ spanOf H := subset_closure (mem_range_self _)

theorem vault_carry (c : certified A s vault) (b : describes s H) :
    works A (friend A s (H 0) '' spanOf H) := by
  refine ⟨?_,carry_palette c (begins H 0) isClosed_closure.isCompact ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact bright _ _ _ _
  · intro k
    obtain ⟨m,t⟩ := varying_row b k
    refine ⟨m,fun l d => ?_⟩
    by_cases a : issue l = vault
    · obtain ⟨i,r⟩ := t l d
      exact ⟨_,begins H i,by rw [vault_signal c.1 a,sub_sub_cancel,r]⟩
    · exact ⟨_,begins H 0,by rw [quiet c.1 a,sub_zero]⟩

def holds (A : Bank) (D : Shade) := ∃ K, works A K ∧ display '' K ⊆ D

theorem can_show (r : depicts C j₀ S) (e : (q,H) ∈ S) :
    ∃ f : Hue → State, Continuous f ∧ LeftInverse display f ∧
      works (deposit (Nodes.graph C (j₀ q))) (f '' spanOf H) := by
  obtain ⟨y,a,b⟩ := r.2 _ _ e
  obtain ⟨s,g,t,p⟩ := select_branch a vault
  refine ⟨_,home_colour _ _ _,reads_back _ _ _,vault_carry ⟨g,?_⟩ (along t p b)⟩
  rwa [deposited]

theorem full_spectrum (A : Bank) : holds A univ := by
  obtain ⟨K,w⟩ := some_carrier A
  exact ⟨K,w,subset_univ _⟩

theorem by_branch (r : depicts C j₀ S) (e : (q,H) ∈ S) (w : spanOf H ⊆ D) :
    holds (deposit (Nodes.graph C (j₀ q))) D := by
  obtain ⟨f,_,b,t⟩ := can_show r e
  refine ⟨_,t,?_⟩
  rintro _ ⟨_,⟨c,a,rfl⟩,rfl⟩
  rw [b c];exact w a
end
end Lens

#print axioms Lens.deposited
#print axioms Lens.deposit_cont
#print axioms Lens.exceptional
#print axioms Lens.begins
#print axioms Lens.vault_carry
#print axioms Lens.can_show
#print axioms Lens.full_spectrum
#print axioms Lens.by_branch
