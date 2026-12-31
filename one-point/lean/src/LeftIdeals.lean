import Mathlib.Combinatorics.Hindman
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice
import Mathlib.Topology.Sequences

/-!
Addition is Mathlib's extension in the order
  A ∈ p + q  iff  {s | {t | s+t ∈ A} ∈ q} ∈ p.
Minimality below is among all nonempty left ideals, with no
topological qualifier. All times in the semigroup are positive.
-/
namespace Inside
noncomputable section
open Set Function Filter Classical
attribute [local instance] Ultrafilter.addSemigroup

abbrev Days := Set ℕ+
abbrev Beta := Ultrafilter ℕ+

def leftIdeal (L : Set Beta) :=
  L.Nonempty ∧ ∀ p : Beta, ∀ q ∈ L, p+q ∈ L

def minimalLeft (L : Set Beta) :=
  leftIdeal L ∧ ∀ M, leftIdeal M → M ⊆ L → M = L

def Central (A : Days) := ∃ L, minimalLeft L ∧ ∃ p ∈ L, p+p = p ∧ A ∈ p

def Strong (A : Days) := ∀ L, minimalLeft L → ∃ p ∈ L, p+p = p ∧ A ∈ p

def Thick (H : Days) := ∀ F : Finset ℕ+, ∃ t : ℕ+, ∀ i ∈ F, i+t ∈ H

def Along (A : Days) := ∀ H : Days, Thick H → Central (A ∩ H)

variable {A B H : Days} {L : Set Beta} {p q : Beta}

theorem convention : A ∈ p+q ↔ {s | {t | s+t ∈ A} ∈ q} ∈ p := Iff.rfl

theorem full_image (q : Beta) :
    leftIdeal (Set.range (fun p => p+q)) ∧ IsClosed (Set.range (fun p => p+q)) := by
  refine ⟨⟨⟨_,q,rfl⟩,?_⟩,(isCompact_range (Ultrafilter.continuous_add_left q)).isClosed⟩
  rintro p _ ⟨r,rfl⟩
  exact ⟨p+r,add_assoc _ _ _⟩

theorem choose_minimal (a : leftIdeal L) : ∃ K ⊆ L, minimalLeft K := by
  obtain ⟨q,h⟩ := a.1
  let S := {K : Set Beta | K ⊆ L ∧ leftIdeal K ∧ IsClosed K}
  have y : Set.range (fun p => p+q) ∈ S :=
    ⟨Set.range_subset_iff.mpr (fun p => a.2 p _ h), full_image q⟩
  have z : ∃ K ∈ S, ∀ M ∈ S, M ⊆ K → M = K := by
    apply zorn_superset
    intro b s c
    rcases b.eq_empty_or_nonempty with e|n
    · exact ⟨_,y,fun i t => (by simp [e] at t)⟩
    have r : ∀ K ∈ b, K ⊆ L ∧ leftIdeal K ∧ IsClosed K := fun _ v => s v
    obtain ⟨K,k⟩ := n
    refine ⟨⋂₀ b,⟨(sInter_subset_of_mem k).trans (r K k).1,⟨?_,?_⟩,
      isClosed_sInter fun M m => (r M m).2.2⟩, fun _ t => sInter_subset_of_mem t⟩
    · rw [sInter_eq_iInter]
      exact @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ _ _ (show Nonempty b from ⟨⟨K,k⟩⟩)
        ((↑) : b → Set Beta) (DirectedOn.directed_val (IsChain.directedOn c.symm))
        (fun i => (r _ i.prop).2.1.1) (fun i => (r _ i.prop).2.2.isCompact)
        (fun i => (r _ i.prop).2.2)
    · exact fun p u v => mem_sInter.mpr (fun K t => (r K t).2.1.2 p u (mem_sInter.mp v K t))
  obtain ⟨K,u,v⟩ := z
  refine ⟨K,u.1,u.2.1,fun M m b => ?_⟩
  obtain ⟨f,g⟩ := m.1
  have w : Set.range (fun p => p+f) ⊆ M := Set.range_subset_iff.mpr fun p => m.2 p _ g
  have e := v _ ⟨w.trans (b.trans u.1),full_image f⟩ (w.trans b)
  exact Subset.antisymm b (e ▸ w)

theorem fill (l : minimalLeft L) (h : q ∈ L) : Set.range (fun p => p+q) = L :=
  l.2 _ (full_image q).1 (Set.range_subset_iff.mpr fun p => l.1.2 p _ h)

theorem left_closed (l : minimalLeft L) : IsClosed L := by
  obtain ⟨q,h⟩ := l.1.1
  rw [←fill l h]
  exact (full_image q).2

theorem take_idempotent (l : minimalLeft L) : ∃ p ∈ L, p+p=p :=
  exists_idempotent_in_compact_add_subsemigroup Ultrafilter.continuous_add_left L l.1.1
    (left_closed l).isCompact (fun r _ => l.1.2 r)

theorem right_unit (l : minimalLeft L) (v : p ∈ L) (e : p+p=p) (w : q ∈ L) : q+p=q := by
  rw [←fill l v] at w
  obtain ⟨r,rfl⟩ := w
  rw [add_assoc,e]

end
end Inside

#print axioms Inside.convention
#print axioms Inside.full_image
#print axioms Inside.choose_minimal
#print axioms Inside.fill
#print axioms Inside.left_closed
#print axioms Inside.take_idempotent
#print axioms Inside.right_unit
