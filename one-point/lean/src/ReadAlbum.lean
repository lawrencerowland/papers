import MarkedBranch
import Instructions
/-! What the last selected prefix tells us. At every high level all readings are accurate at a prescribed precision, including when the row changes. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}

open Nodes
def describes (s : Word) (H : Album) :=
  ∀ n, ∃ m, ∀ k ≥ m, n ≤ stage s k ∧ page s k = number (stage s k) H

theorem last_after (e : a ∈ laterOn s i) (d : a < k) :
    lastMark s k ∈ laterOn s i ∧ a ≤ lastMark s k := by
  let D := (Finset.range k).filter (fun t => s t = true)
  have b : a ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr d,e.2⟩
  have r : a ≤ lastMark s k := Finset.le_sup (f:=id) b
  obtain ⟨j,v,w⟩ := Finset.exists_mem_eq_sup D ⟨a,b⟩ id
  have l : lastMark s k = j := w
  exact ⟨⟨e.1.trans_le r,by rw [l];exact (Finset.mem_filter.mp v).2⟩,r⟩

theorem along (e : Clique (graph C o) (laterOn s i)) (u : extendsAll (laterOn s i) y₀)
    (w : packed y₀ H) : describes s H := by
  intro n
  obtain ⟨a,c,v⟩ := arbitrarily_far e (n+1)
  refine ⟨a+1,fun k p => ?_⟩
  obtain ⟨t,l⟩ := last_after c p
  have r : n+1 ≤ (node (lastMark s k)).1 := by
    rcases l.eq_or_lt with r|r
    · rwa [←r]
    have f : Edge C o a (lastMark s k) := of_decide_eq_true (e.2 _ c _ t r)
    exact v.trans f.1.le
  have j : stage s k < (node (lastMark s k)).1 := by unfold stage;omega
  refine ⟨by unfold stage;omega,?_⟩
  rw [page,u _ t _ j,w _]

theorem exact_page (e : page s k = number (stage s k) H) :
    take (stage s k + 1) (render s k) = take (stage s k + 1) (H (row k % (stage s k + 1))) := by
  rw [render,showTable,e,take_pad,returns_table]
  rfl

theorem correct_row (w : describes s H) (r n : ℕ) :
    ∃ m, ∀ k ≥ m, row k = r → take n (render s k) = take n (H r) := by
  obtain ⟨m,b⟩ := w (n+r)
  refine ⟨m,fun k h l => ?_⟩
  obtain ⟨d,a⟩ := b k h
  have p := exact_page a
  rw [l,Nat.mod_eq_of_lt (by omega : r < stage s k + 1)] at p
  exact lower (by omega) p

theorem varying_row (w : describes s H) (n : ℕ) :
    ∃ m, ∀ k ≥ m, ∃ r, take n (render s k) = take n (H r) := by
  obtain ⟨m,b⟩ := w n
  refine ⟨m,fun k h => ?_⟩
  obtain ⟨d,a⟩ := b k h
  exact ⟨_,lower (by omega) (exact_page a)⟩

theorem vault_signal (b : pick s vault) (a : issue k = vault) (A : Bank) (z : Hue) :
    request (lit A s z) k = z - render s k := by
  have v : special (lit A s z) k := ⟨rfl,a.symm ▸ b,a⟩
  simp only [request,if_pos v,a,reserved,Set.not_mem_empty, and_false,if_false]
  rfl

theorem quiet (b : pick s vault) (a : issue k ≠ vault) (A : Bank) (z : Hue) :
    request (lit A s z) k = 0 := by
  have h : ¬pick s (issue k) := fun r => a (one_pick r b)
  simp [request,special,lit,h]
end
end Lens

#print axioms Lens.last_after
#print axioms Lens.along
#print axioms Lens.exact_page
#print axioms Lens.correct_row
#print axioms Lens.varying_row
#print axioms Lens.vault_signal
#print axioms Lens.quiet
