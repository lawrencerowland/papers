import CalmTransfer
/-! An irredundant section inside the plan, anchored at the chosen idempotent image. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable [Layout] {k l i j a b r n m t : ℕ} {z g h : Hue} {s : Word} {A B : Bank}
variable {u v : Tag} {K U V : Set Tape} {x y : Tape} {P : Inside.Beta} {L : Set Inside.Beta}

theorem calm_anchor (b : tapeWorks A K) (a : x ∈ K)
    (e : P+P=P) (r : ∀ n, calmTimes n ∈ P)
    (l : travel nextBit P (beginTape A) = x) (w : orbitUpper P K) :
    ∃ B s z i, certified B s i ∧ litTape B s z z = x ∧ minimalPlan A B s z ⊆ K := by
  obtain ⟨v,d,p₀,q⟩ := calm_label b a e r l w
  have h : present K v d := image_mono (f:=Subtype.val) (singleton_subset_iff.mpr a) p₀
  obtain ⟨u,i,j⟩ := selected_tag b h
  rcases v with ⟨x',B,s,z⟩
  change x'=true at u
  subst x'
  have c := q {x} (by simp) _ _ p₀
  rw [offset_twice] at c
  have m : litTape B s z z ∈ ({x} : Set Tape) := by
    apply (undressed _ _ _ _).mp
    rw [sub_self]
    exact c
  refine ⟨B,s,z,i,j,mem_singleton_iff.mp m,?_⟩
  rintro _ ⟨g,d',rfl⟩
  obtain ⟨u,f,v',t'⟩ := transfer_all b d'
  have n := q K (by simp) _ _ v'
  have k := t' _ _ ⟨rfl,rfl⟩ _ n
  have y := q K (by simp) _ _ k
  have E : d+(f+(d+f)+(0,z-g)) = (0,z-g) := by
    exact ((add_zero _).symm.trans (cancel_transfers d f (z-g)))
  rw [E,pair_flip z g] at y
  exact (undressed _ _ _ _).mp y

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
variable {S : Y → Y} {y₀ : Y} {W : Set Y}

theorem follows_fibre (r : Continuous S) (h : travel S P y₀ = y₀) (x : Tape) :
    travel nextBit P x ∈ Chorus.fibre nextBit x S y₀ ∧
      orbitUpper P (Chorus.fibre nextBit x S y₀) := by
  let R := pairTrace nextBit x S y₀
  have d : IsClosed R := isClosed_closure
  have e := travel_at S P y₀
  rw [h] at e
  refine ⟨over_start.mp (d.mem_of_tendsto ((travel_at nextBit P x).prod_mk_nhds e)
    (eventually_of_forall fun n => pair_at nextBit x S y₀ n.property)),?_⟩
  intro V o b
  have w : overAt R y₀ ⊆ V := fun _ l => b (over_start.mp l)
  apply (e.eventually ((open_above d o).eventually_mem w)).mono
  intro t v z j
  exact v (pair_move continuous_next r _ (over_start.mpr j))

theorem close_through (r : Continuous S) (h : travel S P y₀ = y₀)
    (o : IsOpen W) (b : y₀ ∈ W) (x : Tape)
    (a : ∀ t : ℕ, 0 < t → S^[t] y₀ ∈ W → nextBit^[t] x ∈ U) :
    ∀ᶠ n : ℕ+ in P, MapsTo nextBit^[n.val] (Chorus.fibre nextBit x S y₀) (closure U) := by
  have e := travel_at S P y₀
  rw [h] at e
  apply (e.eventually (o.eventually_mem b)).mono
  intro n k z j
  refine closure_mono ?_ (pair_local o k (pair_move continuous_next r n.val (over_start.mpr j)))
  rintro _ ⟨t,v,u,rfl⟩
  exact a t v u

end
end Lens

#print axioms Lens.calm_anchor
#print axioms Lens.follows_fibre
#print axioms Lens.close_through
