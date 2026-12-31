import Allocate
import Visits

/-! Open target sets. Neither metrizability nor a shared state space is required. -/
namespace Joint
noncomputable section
open Set Blue Classical Function

variable {X : Type*} [TopologicalSpace X]

def Diary (T : X → X) (x : X) (U : Set X) : Dates :=
  {t | 0 < t ∧ T^[t] x ∈ U}

def Windows (T : X → X) (x : X) : Lamps :=
  {S | ∃ U, IsOpen U ∧ S = Diary T x U}

theorem joint_open [CompactSpace X] {T : X → X} (c : Continuous T)
    (p : Minimal T) (x : X) : Together (Windows T x) := by
  intro F h f a L
  have g (S : Dates) : ∃ U, IsOpen U ∧ (S ∈ F → S = Diary T x U) := by
    by_cases s : S ∈ F
    · obtain ⟨U,q,e⟩ := h s
      exact ⟨U,q,fun _ => e⟩
    · exact ⟨∅,isOpen_empty,fun k => (s k).elim⟩
  choose U e v using g
  let I := fun S : Dates => {i : ℕ | i ≤ L ∧ a+i ∈ S}
  have m (S) : (I S).Finite := (band _).subset (fun _ k => k.1)
  let W := ⋂ S ∈ F, ⋂ i ∈ I S, (T^[i] ⁻¹' U S)
  have o : IsOpen W := f.isOpen_biInter fun S _ =>
    (m S).isOpen_biInter fun i _ => (e S).preimage (c.iterate _)
  have z : T^[a] x ∈ W := by
    refine mem_iInter₂.mpr fun S t => mem_iInter₂.mpr fun i l => ?_
    have j : a+i ∈ S := l.2
    rw [v S t] at j
    change T^[i] (T^[a] x) ∈ U S
    rw [←iterate_add_apply,Nat.add_comm]
    exact j.2
  obtain ⟨d,r⟩ := bounded p c x o ⟨_,z⟩
  refine ⟨d,fun b => ?_⟩
  obtain ⟨t,l,k,m',w⟩ := r b
  refine ⟨t,l,k,fun S u i h' q => ?_⟩
  have j : T^[i] (T^[t] x) ∈ U S := mem_iInter₂.mp (mem_iInter₂.mp w _ u) i ⟨h',q⟩
  rw [v S u]
  refine ⟨by omega,?_⟩
  rwa [Nat.add_comm,iterate_add_apply]

theorem locations (E : ℕ → Type*) [∀ i, TopologicalSpace (E i)] [∀ i, CompactSpace (E i)]
    (T : ∀ i, E i → E i) (x : ∀ i, E i) (q : ∀ i, Continuous (T i)) (r : ∀ i, Minimal (T i))
    (A : ℕ → Dates) (u : ℕ → ℕ → ℕ) (e : ∀ i, Escapes (u i)) :
    ∃ b : ℕ → ℕ, ∀ i, ∀ U : Set (E i), IsOpen U → PS (A i ∩ Diary (T i) (x i) U) →
      ∀ c, PS ({n ∈ A i | b (u i n) = c} ∩ Diary (T i) (x i) U) := by
  obtain ⟨b,g⟩ := positive_bundles A u (fun i => Windows (T i) (x i)) e
    (fun i => joint_open (q i) (r i) _)
  exact ⟨b,fun i U o => g i _ ⟨U,o,rfl⟩⟩

end
end Joint

#print axioms Joint.joint_open
#print axioms Joint.locations
