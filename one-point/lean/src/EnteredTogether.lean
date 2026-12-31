import OpenVisits
import RightAndTogether
/-! Finite lists can return simultaneously to their own neighbourhoods on the inside of an open target. All tests use a common date for the requested list. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

def insideTogether (T : X → X) (K U : Set X) :=
  ∀ F : Finset (requestAt K),
    Often (fun n => 0 < n ∧ ∀ a ∈ F, T^[n] a.val.1 ∈ a.val.2 ∩ U)

def insideFixed (T : X → X) (p : Inside.Beta) (K U : Set X) :=
  ∀ y ∈ K, travel T p y = y ∧ positiveDates (Diary T y U) ∈ p

theorem inside_common : insideTogether T K U ↔
    ∀ L, Inside.minimalLeft L → ∃ p ∈ L, insideFixed T p K U := by
  constructor
  · intro h M v
    let D (a : requestAt K) := {t : ℕ+ | T^[t.val] a.val.1 ∈ a.val.2 ∩ U}
    have d (F : Finset (requestAt K)) : ∃ p ∈ M, ∀ a ∈ F, D a ∈ p := by
      obtain ⟨p,b,w⟩ := (often_ideals (A:={n |
        0 < n ∧ ∀ a ∈ F, T^[n] a.val.1 ∈ a.val.2 ∩ U})).mp (h F) _ v
      exact ⟨p,b,fun a l => Filter.mem_of_superset w fun _ u => u.2 a l⟩
    obtain ⟨q,b,r⟩ := one_left v D d
    refine ⟨q,b,fun y a => ⟨?_,?_⟩⟩
    · apply tendsto_nhds_unique (travel_at T q y)
      exact tendsto_nhds.mpr fun V o l =>
        Filter.mem_of_superset (r ⟨(y,V),a,o,l⟩) fun _ w => w.1
    · exact Filter.mem_of_superset (r ⟨(y,univ),a,isOpen_univ,mem_univ _⟩)
        fun t w => ⟨t.property,w.2⟩
  intro v F
  apply (often_ideals (A:={n |
    0 < n ∧ ∀ a ∈ F, T^[n] a.val.1 ∈ a.val.2 ∩ U})).mpr
  intro M l
  obtain ⟨p,b,h⟩ := v _ l
  have e : ∀ a ∈ F, ∀ᶠ t : ℕ+ in p, T^[t.val] a.val.1 ∈ a.val.2 ∩ U := by
    intro a _
    obtain ⟨r,v⟩ := h a.val.1 a.property.1
    have q : ∀ᶠ t : ℕ+ in p, T^[t.val] a.val.1 ∈ a.val.2 := by
      apply travel_at T p a.val.1
      rw [r]
      exact a.property.2.1.mem_nhds a.property.2.2
    exact eventually_of_mem (inter_mem q v) fun _ w => ⟨w.1,w.2.2⟩
  have w := (eventually_all_finite F.finite_toSet (l:=(p : Filter ℕ+))
    (p:=fun a (t : ℕ+) => T^[t.val] a.val.1 ∈ a.val.2 ∩ U)).mpr e
  exact ⟨p,b,w.mono fun t a => ⟨t.property,a⟩⟩

theorem inside_fixed_by (c : Continuous T) (m : Minimal T) (o : IsOpen U)
    (w : insideFixed T p K U) (v : Inside.minimalLeft L) (h : q ∈ L)
    (e : q+p=p) : insideFixed T q K U := by
  intro y l
  obtain ⟨f,b⟩ := w y l
  have a := congrFun (travel_add c q p) y
  rw [e,comp_apply,f] at a
  have z := visits_after (x:=y) c m o v h p
  rw [e,f] at z
  exact ⟨a.symm,z.mp b⟩

theorem inside_closure (h : insideTogether T K U) : K ⊆ closure U := by
  obtain ⟨M,_,v⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
    ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
  obtain ⟨p,_,w⟩ := inside_common.mp h M v
  intro y l
  obtain ⟨f,b⟩ := w y l
  have r : travel T p y ∈ closure U :=
    isClosed_closure.mem_of_tendsto (travel_at T p y)
      (eventually_of_mem b fun _ a => subset_closure a.2)
  rwa [f] at r
end
end Lens

#print axioms Lens.inside_common
#print axioms Lens.inside_fixed_by
#print axioms Lens.inside_closure
