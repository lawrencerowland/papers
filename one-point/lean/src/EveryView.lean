import EachIdeal
import FixEachStart
/-! For every pointwise limit of powers some marked position can still become proximal to the start. The mark can depend on the limit. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T f g : X → X} {x y : X} {U K J : Set X}
variable {p q : Inside.Beta} {L R : Set Inside.Beta} {d : ℕ}
variable {V W : Set X} {a b : ℕ} {A : Dates}

def escorts (T : X → X) (x : X) (K : Set X) :=
  ∀ f ∈ envelope T, ∃ y ∈ K, meetAt T (f x) (f y)

def coincidesOn (T : X → X) (x y : X) (L : Set Inside.Beta) :=
  ∀ p ∈ L, travel T p x = travel T p y

theorem coincidesOn_left (c : Continuous T) (v : Inside.minimalLeft L)
    (a : p ∈ L) (u : travel T p x = travel T p y) : coincidesOn T x y L := by
  intro r d
  rw [←Inside.fill v a] at d
  obtain ⟨s,rfl⟩ := d
  rw [travel_add c,comp_apply,comp_apply,u]

theorem escorts_left (c : Continuous T) (h : escorts T x K) (v : Inside.minimalLeft L) :
    ∃ y ∈ K, coincidesOn T x y L := by
  obtain ⟨p,a⟩ := v.1.1
  obtain ⟨y,l,f,b,w⟩ := h _ (travel_in T p)
  refine ⟨y,l,?_⟩
  rcases lift_time b with rfl|⟨q,rfl⟩
  · exact coincidesOn_left c v a w
  exact coincidesOn_left c v (v.1.2 q _ a) (by rw [travel_add c];exact w)

theorem escorts_by_left (c : Continuous T)
    (h : ∀ L, Inside.minimalLeft L → ∃ y ∈ K, coincidesOn T x y L) :
    escorts T x K := by
  intro f e
  rcases lift_time e with rfl|⟨p,rfl⟩
  · obtain ⟨M,_,b⟩ := Inside.choose_minimal (show Inside.leftIdeal univ from
      ⟨univ_nonempty,fun _ _ _ => mem_univ _⟩)
    obtain ⟨y,l,w⟩ := h M b
    obtain ⟨r,a⟩ := b.1.1
    exact ⟨y,l,_,travel_in T r,w _ a⟩
  obtain ⟨M,u,v⟩ := Inside.choose_minimal (Inside.full_image p).1
  obtain ⟨y,l,w⟩ := h M v
  obtain ⟨r,a⟩ := v.1.1
  obtain ⟨q,rfl⟩ := u a
  have d := w _ a
  rw [travel_add c] at d
  exact ⟨y,l,_,travel_in T q,d⟩

theorem escorts_iff (c : Continuous T) : escorts T x K ↔
    ∀ L, Inside.minimalLeft L → ∃ y ∈ K, coincidesOn T x y L :=
  ⟨fun h _ r => escorts_left c h r,escorts_by_left c⟩

theorem carries_escorts (c : Continuous T) (a : Chorus.carries T x K) : escorts T x K := by
  intro f h
  obtain ⟨g,l,r,e⟩ := landing_idem c a h
  exact ⟨_,r.1,_,l,(congrFun e x).symm⟩

theorem strong_escorts (c : Continuous T) (m : Minimal T) (o : IsClopen U) :
    Inside.Strong (positiveDates (Diary T x U)) ↔ escorts T x U := by
  constructor
  · intro h
    apply escorts_by_left c
    intro M v
    obtain ⟨p,b,e,w⟩ := h M v
    exact ⟨_,(travel_days o).mp w,coincidesOn_left c v b (congrFun (travel_idem c e) x).symm⟩
  intro h M v
  obtain ⟨y,l,r⟩ := escorts_left c h v
  obtain ⟨p,b,e,f⟩ := fixed_in_each c m y v
  exact ⟨p,b,e,(travel_days o).mpr (by rw [r _ b,f];exact l)⟩
end
end Lens

#print axioms Lens.coincidesOn_left
#print axioms Lens.escorts_left
#print axioms Lens.escorts_by_left
#print axioms Lens.escorts_iff
#print axioms Lens.carries_escorts
#print axioms Lens.strong_escorts
