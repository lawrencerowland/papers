import SwitchCriterion
import FaithfulInputs
import JointPrice
/-! For a proper clopen palette the finite price is exactly the number of distinct colours on a generating list. All menus below are realised on distinct physical starts. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}

def indexedMenu (S : Set (P × Album)) (u : P → Tape) :=
  (∀ q, completeStart (u q)) ∧
  (∀ q D, Chorus.found nextBit (u q) (screened D) ↔
    D = univ ∨ ∃ H, (q,H) ∈ S ∧ spanOf H ⊆ D) ∧ sections nextBit torch screen u S

theorem programme_menu (v : Continuous j) (w : Injective j) (a : AnalyticSet S)
    (l : ∀ q, ∃ H, (q,H) ∈ S) :
    ∃ u, Continuous u ∧ Injective u ∧ indexedMenu S u := by
  obtain ⟨C,d,b,p⟩ := exclusive v w a
  refine ⟨_,begin_cont.comp (deposit_cont.comp ((continuous_graph C).comp v)),?_,
    complete_start d b,fun _ _ => (allowed_iff _ _).symm.trans (permitted_tape d b),
    fun _ _ => tape_section b⟩
  intro q x h
  obtain ⟨H,y⟩ := l q
  obtain ⟨o,e,_⟩ := b.2 _ _ y
  have u := congrFun (bank_injective h) vault
  simp only [comp_apply,deposited] at u
  exact w (p _ _ _ e (same_branch d e u))

def affordable (n : ℕ) (H : Album) := ∃ y : Fin (n+1) → Hue, range H ⊆ range y

theorem menu_any (v : indexedMenu S u) (a : IsClosed D) (l : D ≠ univ) :
    Chorus.found nextBit (u q) (screened D) ↔ ∃ H, (q,H) ∈ S ∧ range H ⊆ D := by
  rw [v.2.1,or_iff_right l]
  exact ⟨fun ⟨H,h,r⟩ => ⟨H,h,subset_closure.trans r⟩,
    fun ⟨H,h,r⟩ => ⟨H,h,closure_minimal r a⟩⟩

theorem menu_price (v : indexedMenu S u) (l : D ≠ univ) (n : ℕ) :
    finiteTest nextBit (u q) (screened D) n ↔
      ∃ H, (q,H) ∈ S ∧ range H ⊆ D ∧ affordable n H := by
  constructor
  · rintro ⟨y,r,b⟩
    let C := range (screen ∘ y)
    have e : C ⊆ D := range_subset_iff.mpr fun i => (r (mem_range_self i)).2
    have g : Chorus.found nextBit (u q) (screened C) := by
      refine ⟨_,?_,b⟩
      rintro _ ⟨i,rfl⟩
      exact ⟨(r (mem_range_self i)).1,mem_range_self (f:=screen ∘ y) i⟩
    have p : C ≠ univ := fun k => l (Subset.antisymm (subset_univ _) (k ▸ e))
    obtain ⟨H,f,z⟩ := (menu_any v (finite_range _).isClosed p).mp g
    exact ⟨H,f,z.trans e,_,z⟩
  · rintro ⟨H,h,r,y,t⟩
    obtain ⟨z,m⟩ := shrink_tuple (x:=y) (range_nonempty H) t
    have a : IsClosed (range H) := m ▸ (finite_range z).isClosed
    obtain ⟨f,_,g,j,p⟩ := v.2.2 q H h
    refine ⟨f ∘ z,?_,?_⟩ <;> rw [range_comp,m]
    · rintro _ ⟨c,i,rfl⟩
      exact ⟨j (mem_range_self _),show screen (f c) ∈ D by rw [g c];exact r i⟩
    · exact p _ a (closure_minimal Subset.rfl a)

end
end Lens

#print axioms Lens.programme_menu
#print axioms Lens.menu_any
#print axioms Lens.menu_price
