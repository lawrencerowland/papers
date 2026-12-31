import SyndeticDates
import EveryView
/-! Almost periodic sets use synchronous returns of every finite list to its own neighbourhoods. No closedness is required. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

abbrev requestAt (K : Set X) := {a : X × Set X // a.1 ∈ K ∧ IsOpen a.2 ∧ a.1 ∈ a.2}

def periodicTogether (T : X → X) (K : Set X) :=
  ∀ F : Finset (requestAt K),
    Often (fun n => 0 < n ∧ ∀ a ∈ F, T^[n] a.val.1 ∈ a.val.2)

def agrees (T : X → X) (p : Inside.Beta) (K : Set X) :=
  ∀ y ∈ K, travel T p y = y

theorem common_fixer : periodicTogether T K ↔
    ∀ L, Inside.minimalLeft L → ∃ p ∈ L, agrees T p K := by
  constructor
  · intro h M v
    let D (a : requestAt K) := {t : ℕ+ | T^[t.val] a.val.1 ∈ a.val.2}
    have d (F : Finset (requestAt K)) : ∃ p ∈ M, ∀ a ∈ F, D a ∈ p := by
      obtain ⟨p,b,w⟩ := (often_ideals (A:={n |
        0 < n ∧ ∀ a ∈ F, T^[n] a.val.1 ∈ a.val.2})).mp (h F) _ v
      exact ⟨p,b,fun a l => Filter.mem_of_superset w fun _ u => u.2 a l⟩
    obtain ⟨q,b,r⟩ := one_left v D d
    refine ⟨q,b,fun y a => ?_⟩
    apply tendsto_nhds_unique (travel_at T q y)
    exact tendsto_nhds.mpr fun V o l => r ⟨(y,V),a,o,l⟩
  intro v F
  apply (often_ideals (A:={n |
    0 < n ∧ ∀ a ∈ F, T^[n] a.val.1 ∈ a.val.2})).mpr
  intro M l
  obtain ⟨p,b,h⟩ := v _ l
  have e : ∀ a ∈ F, ∀ᶠ t : ℕ+ in p, T^[t.val] a.val.1 ∈ a.val.2 := by
    intro a _
    apply travel_at T p a.val.1
    rw [h _ a.property.1]
    exact a.property.2.1.mem_nhds a.property.2.2
  have w := (eventually_all_finite F.finite_toSet (l:=(p : Filter ℕ+))
    (p:=fun a (t : ℕ+) => T^[t.val] a.val.1 ∈ a.val.2)).mpr e
  exact ⟨p,b,w.mono fun t a => ⟨t.property,a⟩⟩

theorem agrees_closed (T : X → X) (K : Set X) : IsClosed {p | agrees T p K} := by
  have e : {p | agrees T p K} = ⋂ y ∈ K, {p | travel T p y = y} := by
    ext z
    simp only [mem_setOf_eq,mem_iInter,agrees]
  rw [e]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply y).comp (travel_cont T)) continuous_const

theorem fixes_together (c : Continuous T) (h : periodicTogether T K)
    (v : Inside.minimalLeft L) : ∃ p ∈ L, p+p=p ∧ agrees T p K := by
  let S := L ∩ {p | agrees T p K}
  have b : S.Nonempty := by
    obtain ⟨p,u,g⟩ := common_fixer.mp h _ v
    exact ⟨p,u,g⟩
  have d : IsClosed S := (Inside.left_closed v).inter (agrees_closed T K)
  have r : ∀ p ∈ S, ∀ q ∈ S, p+q ∈ S := by
    rintro p ⟨_,e⟩ q ⟨a,w⟩
    refine ⟨v.1.2 p _ a,fun y g => ?_⟩
    rw [travel_add c,comp_apply,w _ g,e _ g]
  obtain ⟨p,u,g⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left S b d.isCompact r
  exact ⟨p,u.1,g,u.2⟩
end
end Lens

#print axioms Lens.common_fixer
#print axioms Lens.agrees_closed
#print axioms Lens.fixes_together
