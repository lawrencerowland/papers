import CountingBasis
import Mathlib.Order.FixedPoints
/-! A compact space of scripts. A leaf can ask an arbitrary open question. Other nodes negate the disjunction of their children. Even an ill-founded script admits a pair of scores. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
abbrev IndexPath := List ℕ
abbrev Script := IndexPath → Word
abbrev Score := IndexPath → Bool

theorem open_index : ∃ b : ℕ → Set Script, (∀ i, IsOpen (b i)) ∧
    ∀ V : Set Script, IsOpen V → ∀ x ∈ V, ∃ i, x ∈ b i ∧ b i ⊆ V := by
  let U := countableBasis Script
  haveI : Nonempty U := by
    obtain ⟨W,d,_⟩ := (isBasis_countableBasis Script).mem_nhds_iff.mp
      (isOpen_univ.mem_nhds (mem_univ (fun _ _ => false)))
    exact ⟨⟨W,d⟩⟩
  obtain ⟨f,q⟩ := exists_surjective_nat (↥U)
  refine ⟨fun i => (f i).val,fun i => isOpen_of_mem_countableBasis (f i).property,fun V o x b => ?_⟩
  obtain ⟨D,j,p,t⟩ := (isBasis_countableBasis Script).mem_nhds_iff.mp (o.mem_nhds b)
  obtain ⟨i,u⟩ := q ⟨D,j⟩
  exact ⟨i,by dsimp only;rw [u];exact ⟨p,t⟩⟩

def door := choose open_index

def verdict (c x : Script) (Y : Set IndexPath) :=
  {p : IndexPath | (c p 0 = true ∧ ∃ i, c p (i+1) = true ∧ x ∈ door i) ∨
    (c p 0 = false ∧ ∀ i : ℕ, p ++ [i] ∉ Y)}

theorem reverses (c x : Script) : Antitone (verdict c x) := by
  intro U V h p b
  rcases b with a|⟨l,w⟩
  · exact Or.inl a
  · exact Or.inr ⟨l,fun i d => w i (h d)⟩

def selected (w : Score) := {p | w p = true}
def records (c x : Script) (u v : Score) :=
  ∀ p, u p = true ↔ p ∈ verdict c x (selected v)
def scored (c x : Script) (u v : Score) := records c x u v ∧ records c x v u

theorem always_scored (c x : Script) : ∃ u v, scored c x u v := by
  let f := verdict c x
  let F : Set IndexPath →o Set IndexPath :=
    ⟨f ∘ f,fun _ _ h => reverses c x (reverses c x h)⟩
  let Y := OrderHom.lfp F
  let u := fun p => decide (p ∈ Y)
  let v := fun p => decide (p ∈ f Y)
  have a : selected u = Y := by ext;simp [selected,u]
  have b : selected v = f Y := by ext;simp [selected,v]
  have e : verdict c x (f Y) = Y := F.map_lfp
  exact ⟨u,v,fun p => by rw [b,e];exact decide_eq_true_eq.to_iff,
    fun p => by rw [a];exact decide_eq_true_eq.to_iff⟩

def partOf {α : Type} (f : IndexPath → α) (i : ℕ) := fun p : IndexPath => f (i::p)

theorem child_record {c x : Script} {u v : Score} (w : records c x u v) (i : ℕ) :
    records (partOf c i) x (partOf u i) (partOf v i) := by
  intro p
  exact w (i::p)

theorem child_scored {c x : Script} {u v : Score} (w : scored c x u v) (i : ℕ) :
    scored (partOf c i) x (partOf v i) (partOf u i) :=
  ⟨child_record w.2 i,child_record w.1 i⟩
end
end Lens

#print axioms Lens.open_index
#print axioms Lens.reverses
#print axioms Lens.always_scored
#print axioms Lens.child_record
#print axioms Lens.child_scored
