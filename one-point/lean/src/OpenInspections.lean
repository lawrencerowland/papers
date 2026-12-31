import ClosedInspection
/-! Every finite party aims at the whole closed plan, on the inside of the open target. The marks need not return to their own places. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

def inspectsFromInside (T : X → X) (x : X) (K U : Set X) :=
  ∀ F ⊆ insert x K, F.Finite → ∀ V, IsOpen V → K ⊆ V →
    Often (fun t => 0 < t ∧ MapsTo T^[t] F (V ∩ U))

def sendsInside (T : X → X) (x : X) (K U : Set X) :=
  {p : Inside.Beta | ∀ y ∈ insert x K,
    travel T p y ∈ K ∧ positiveDates (Diary T y U) ∈ p}

theorem sends_closed (T : X → X) (x : X) (U : Set X) (w : IsClosed K) :
    IsClosed (sendsInside T x K U) := by
  let D (y : X) := {p : Inside.Beta | travel T p y ∈ K}
  let F (y : X) := {p : Inside.Beta | positiveDates (Diary T y U) ∈ p}
  have e : sendsInside T x K U = ⋂ y ∈ insert x K, D y ∩ F y := by
    ext p
    simp only [sendsInside,mem_setOf_eq,mem_iInter,D,F,mem_inter_iff]
  rw [e]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    (w.preimage ((continuous_apply y).comp (travel_cont T))).inter (ultrafilter_isClosed_basic _)

theorem send_test (w : IsClosed K) :
    inspectsFromInside T x K U ↔
    ∀ L, Inside.minimalLeft L → ∃ p ∈ L, p ∈ sendsInside T x K U := by
  constructor
  · intro h M v
    let I := {V : Set X // IsOpen V ∧ K ⊆ V}
    let J := ↥(insert x K) × I
    let D := fun d : J => positiveDates (Diary T d.1.val (d.2.val ∩ U))
    have b (F : Finset J) : ∃ p ∈ M, ∀ i ∈ F, D i ∈ p := by
      let G := (fun d : J => d.1.val) '' (F : Set J)
      let V := ⋂ i ∈ F, (i : J).2.val
      have l : G ⊆ insert x K := image_subset_iff.mpr (fun d _ => d.1.property)
      have o : IsOpen V := isOpen_biInter_finset fun i _ => i.2.property.1
      have a : K ⊆ V := fun _ z => mem_iInter₂.mpr fun i _ => i.2.property.2 z
      obtain ⟨p,r,d⟩ := (often_ideals (A:={n | 0 < n ∧ MapsTo T^[n] G (V ∩ U)})).mp
        (h G l (F.finite_toSet.image _) V o a) M v
      refine ⟨p,r,fun i s => Filter.mem_of_superset d fun t z => ?_⟩
      have f := z.2 (mem_image_of_mem (fun d : J => d.1.val) (show i ∈ (F : Set J) from s))
      exact ⟨t.property,mem_iInter₂.mp f.1 i s,f.2⟩
    obtain ⟨p,r,d⟩ := one_left v D b
    refine ⟨p,r,fun y s => ⟨?_,?_⟩⟩
    · apply sealed_target w
      intro V o a
      apply isClosed_closure.mem_of_tendsto (travel_at T p y)
      exact eventually_of_mem (d (⟨y,s⟩,⟨V,o,a⟩)) fun _ e => subset_closure e.2.1
    exact Filter.mem_of_superset (d (⟨y,s⟩,⟨univ,isOpen_univ,subset_univ _⟩))
      fun t e => ⟨t.property,e.2.2⟩
  intro h F b f V o a
  apply (often_ideals (A:={n | 0 < n ∧ MapsTo T^[n] F (V ∩ U)})).mpr
  intro M v
  obtain ⟨p,r,d⟩ := h M v
  have u : ∀ y ∈ F, ∀ᶠ t : ℕ+ in p, T^[t.val] y ∈ V ∩ U := by
    intro y j
    obtain ⟨k,l⟩ := d _ (b j)
    have z : ∀ᶠ t : ℕ+ in p, T^[t.val] y ∈ V := travel_at _ _ _ (o.mem_nhds (a k))
    exact eventually_of_mem (inter_mem z l) fun _ w => ⟨w.1,w.2.2⟩
  have e := (eventually_all_finite f
    (p:=fun y (t : ℕ+) => T^[t.val] y ∈ V ∩ U) (l:=(p : Filter ℕ+))).mpr u
  exact ⟨p,r,e.mono fun t g => ⟨t.property,fun _ a => g _ a⟩⟩
end
end Lens

#print axioms Lens.sends_closed
#print axioms Lens.send_test
