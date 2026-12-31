import RightIdeals
import PairCriterion
/-! Positive ultrafilter limits of the powers. The order of addition is the one used in Three questions about strongly central sets. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}

def travel (T : X → X) : Inside.Beta → X → X :=
  Ultrafilter.extend (fun n : ℕ+ => T^[n.val])

def positiveDates (A : Dates) : Inside.Days := {n | n.val ∈ A}

theorem travel_cont (T : X → X) : Continuous (travel T) := continuous_ultrafilter_extend _

theorem travel_limit (T : X → X) (p : Inside.Beta) :
    Tendsto (fun n : ℕ+ => T^[n.val]) (p : Filter ℕ+) (𝓝 (travel T p)) := by
  unfold travel
  exact ultrafilter_extend_eq_iff.mp rfl

theorem travel_at (T : X → X) (p : Inside.Beta) (x : X) :
    Tendsto (fun n : ℕ+ => T^[n.val] x) (p : Filter ℕ+) (𝓝 (travel T p x)) :=
  ((continuous_apply x).tendsto _).comp (travel_limit T p)

theorem travel_in (T : X → X) (p : Inside.Beta) : travel T p ∈ envelope T :=
  (envelope_closed T).mem_of_tendsto (travel_limit T p)
    (eventually_of_forall fun n => time_in T n.val)

theorem travel_pure (T : X → X) (t : ℕ+) : travel T (pure t) = T^[t.val] :=
  congrFun (ultrafilter_extend_extends _) t

theorem lift_time (h : f ∈ envelope T) : f = id ∨ ∃ p, travel T p = f := by
  have b : envelope T ⊆ {id} ∪ range (travel T) := by
    apply closure_minimal _ (isClosed_singleton.union (isCompact_range (travel_cont T)).isClosed)
    rintro _ ⟨t,rfl⟩
    cases t with
    | zero => exact Or.inl rfl
    | succ t => exact Or.inr ⟨_,travel_pure T ⟨t+1,Nat.succ_pos _⟩⟩
  exact b h

theorem travel_add (c : Continuous T) (p q : Inside.Beta) :
    travel T (p+q) = travel T p ∘ travel T q := by
  apply tendsto_nhds_unique (travel_limit T (p+q))
  apply tendsto_nhds.mpr
  intro V o h
  apply (Ultrafilter.eventually_add p q _).mpr
  have a : ∀ᶠ n : ℕ+ in p, T^[n.val] ∘ travel T q ∈ V :=
    (travel_limit T p) ((o.preimage (before_cont _)).mem_nhds h)
  refine a.mono (fun n l => ?_)
  have b : ∀ᶠ m : ℕ+ in q, T^[n.val] ∘ T^[m.val] ∈ V :=
    (travel_limit T q) ((o.preimage (after_cont (c.iterate n.val))).mem_nhds l)
  exact b.mono fun m r => by
    change T^[(n+m).val] ∈ V
    rw [PNat.add_coe,iterate_add]
    exact r

theorem travel_idem (c : Continuous T) (e : p+p = p) :
    travel T p ∘ travel T p = travel T p := (travel_add c _ _).symm.trans (congrArg _ e)

theorem travel_power (e : p+p = p) (a : 0 < d) (T : X → X) (x : X) :
    travel T p x ∈ powerFibre T x d :=
  (power_closed _ _ _).mem_of_tendsto (travel_at T p x)
    ((Inside.divisibility e a).mono fun n g => subset_closure ⟨n.val,g,rfl⟩)

theorem travel_days (o : IsClopen U) :
    positiveDates (Diary T x U) ∈ p ↔ travel T p x ∈ U := by
  refine ⟨fun b => o.1.mem_of_tendsto (travel_at T p x)
    (eventually_of_mem b (fun _ h => h.2)),fun e => ?_⟩
  have h : ∀ᶠ n : ℕ+ in p, T^[n.val] x ∈ U :=
    travel_at T p x (o.2.mem_nhds e)
  exact h.mono (fun n b => ⟨n.property,b⟩)
end
end Lens

#print axioms Lens.travel_cont
#print axioms Lens.travel_limit
#print axioms Lens.travel_at
#print axioms Lens.travel_in
#print axioms Lens.travel_pure
#print axioms Lens.lift_time
#print axioms Lens.travel_add
#print axioms Lens.travel_idem
#print axioms Lens.travel_power
#print axioms Lens.travel_days
