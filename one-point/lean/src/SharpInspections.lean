import ManyChances
/-! After one isolated deletion, k plus one dates suffice in every long window to serve all parties of at most k members. No k dates anywhere will do. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {K : Set RowState} {s v : Dressed} {i j k n m d t : ℕ} {g h : Hue} {a b : Badge}
variable {U V : Set RowState} {r l a₀ : ℕ}

def coversParties {X : Type} (T : X → X) (x : X) (J V : Set X) (k : ℕ) :=
  ∃ b, ∀ n, ∃ t : Fin (k+1) → ℕ,
    (∀ i, n ≤ t i ∧ t i ≤ n+b ∧ 0 < t i ∧ T^[t i] x ∈ V) ∧
    ∀ F : Finset X, F.card ≤ k → (F : Set X) ⊆ J → ∃ i, MapsTo (T^[t i]) (F : Set X) V

def failsParties {X : Type} (T : X → X) (J V : Set X) (k : ℕ) :=
  ∀ t : Fin k → ℕ, (∀ i, 0 < t i) → ∃ F : Finset X,
    F.card ≤ k ∧ (F : Set X) ⊆ J ∧ ∀ i, ¬ MapsTo (T^[t i]) (F : Set X) V

theorem one_per_date {X : Type} {T : X → X} {J Z : Set X}
    (w : ∀ t : ℕ, 0 < t → ¬ MapsTo (T^[t]) J Z) (k : ℕ) : failsParties T J Z k := by
  intro t u
  have a : ∀ i, ∃ y ∈ J, T^[t i] y ∉ Z := by
    intro i
    by_contra! z
    exact w _ (u i) (fun y h => z y h)
  choose y g d using a
  refine ⟨Finset.univ.image y,Finset.card_image_le.trans (by simp),?_,?_⟩
  · intro x b
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp b
    exact g _
  · exact fun i f => d i (f (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem sharp_inspection :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (T : X → X) (_ : Continuous T) (_ : Minimal T) (x : X) (U K J : Set X) (a : X),
      IsClopen U ∧ x ∉ U ∧ K ⊆ U ∧ irredundant T x K ∧ a ∈ K ∧ ¬ meetAt T x a ∧
      J = K \ {a} ∧ IsClosed J ∧
      (∀ V, IsOpen V → J ⊆ V → (∃ D, chances T x K V D) ∧ ∀ k, coversParties T x J V k) ∧
      ∃ W ⊆ U, IsClopen W ∧ J ⊆ W ∧ (∀ t : ℕ, 0 < t → ¬ MapsTo (T^[t]) J W) ∧
        ∀ k, failsParties T J W k := by
  obtain ⟨K,u,c⟩ := pare row_carries
  have b := forced_single u c.1
  have l : K ∩ lightCutᶜ = K \ {solitary} := by rw [← b];ext;simp
  have g : K ⊆ rowLamp := u.trans row_bright
  have e : ∀ t : ℕ, 0 < t → ¬ MapsTo (rowStep^[t]) (K ∩ lightCutᶜ)
      (rowLamp ∩ lightCutᶜ) :=
    fun _ z w => cannot_return u c.1 z (fun _ h => (w h).2)
  refine ⟨RowState,inferInstance,inferInstance,row_meter,rowStep,rowStep_cont,row_minimal,
    baseRow,rowLamp,K,_,solitary,row_lamp_open,row_dark,g,c,every_badge u c.1 _,
    separated_badges _,l,c.1.1.inter light_clopen.compl.1,?_,
    _,inter_subset_left _ _,row_lamp_open.inter light_clopen.compl,
    (fun _ h => ⟨g h.1,h.2⟩),e,one_per_date e⟩
  intro V o w
  obtain ⟨D,h⟩ := many_chances u c.1 o w
  refine ⟨⟨D,h⟩,fun k => ?_⟩
  have a : chances rowStep baseRow (K ∩ lightCutᶜ) V D :=
    ⟨h.1,h.2.1,fun y b => h.2.2 y b.1⟩
  exact all_sizes a k
end
end Lens

#print axioms Lens.one_per_date
#print axioms Lens.sharp_inspection
