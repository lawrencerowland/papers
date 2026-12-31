import LensSystem
/-! The lamp asks only for a marked, unblocked position. Its entire positive diary is shared by all dark starts. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {W : Dates} {R : Set (Chips n)}

def lamp := {x : State | clear (x.val 0)}
def display (x : State) := (x.val 0).2.2
def filterBy (V : Shade) := lamp ∩ display ⁻¹' V
def start (A : Bank) := init (dark A)
def diary (A : Bank) (V : Shade) := Diary step (start A) (filterBy V)
def yes (A : Bank) (V : Shade) := diary A V ∈ central

theorem watch : Continuous (fun x : State => x.val 0) :=
  (continuous_apply _).comp continuous_subtype_val
theorem display_cont : Continuous display := watch.snd.snd
theorem lamp_clopen : IsClopen lamp := by
  let S := {v : Bool × Digit | v.1 = true ∧ v.2 = 0}
  have c := watch.fst.prod_mk watch.snd.fst
  exact ⟨(isClosed_discrete S).preimage c,(isOpen_discrete S).preimage c⟩
theorem filter_open (o : IsOpen V) : IsOpen (filterBy V) :=
  lamp_clopen.2.inter (o.preimage display_cont)
theorem start_cont : Continuous start :=
  init_cont.comp (continuous_const.prod_mk (continuous_id.prod_mk continuous_const))
theorem outside (A : Bank) : start A ∉ lamp := by
  change ¬clear (reel (dark A) 0)
  simp [at_zero,clear,dark]

theorem at_day (u : Tag) (n : ℕ) : (step^[n] (init u)).val 0 = reel u n := by
  rw [ahead,shift,Nat.add_zero];rfl

theorem marked (u : Tag) (n : ℕ) : step^[n] (init u) ∈ lamp ↔ clear (reel u n) := by
  rw [lamp,mem_setOf,at_day]
theorem colour (u : Tag) (n : ℕ) : display (step^[n] (init u)) = (reel u n).2.2 := by
  rw [display,at_day]
theorem prompted (u : Tag) (n : ℕ) (V : Shade) :
    step^[n] (init u) ∈ filterBy V ↔ clear (reel u n) ∧ (reel u n).2.2 ∈ V := by
  rw [filterBy,mem_inter_iff,marked,mem_preimage,colour]
theorem entry (A : Bank) (n : ℕ) (V : Shade) :
    n ∈ diary A V ↔ 0 < n ∧ clear (reel (dark A) n) ∧ (reel (dark A) n).2.2 ∈ V := by
  simp only [diary,start,Diary,mem_setOf,prompted]

theorem fixed (A B : Bank) : Diary step (start A) lamp = Diary step (start B) lamp := by
  ext t
  simp only [Diary,mem_setOf,start,marked]
  exact and_congr_right (same_lamp A B)

theorem all_hues (x : Hue) : ∃ a ∈ lamp, display a = x := by
  let u := lit (fun _ _ _ => true) (fun _ => true) x
  refine ⟨init u,?_,?_⟩
  · change clear (reel u 0)
    simp [clear,at_zero,u,lit]
  · change (reel u 0).2.2 = _
    rw [at_zero];rfl

theorem all_observed (a : State) (o : IsOpen V) (h : V.Nonempty) :
    Often (fun t => t ∈ Diary step a (filterBy V)) := by
  obtain ⟨x,e⟩ := h
  obtain ⟨y,b,rfl⟩ := all_hues x
  exact bounded minimal step_cont a (filter_open o) ⟨y,b,e⟩

theorem empty_fails (A : Bank) : ¬yes A ∅ := by
  rintro ⟨Y,_,_,_,T,_,m,x,U,o,b,e⟩
  obtain ⟨t,p,w⟩ := m x U o ⟨x,b⟩
  exact ((entry _ _ _).mp (e _ p w)).2.2

end
end Lens

#print axioms Lens.watch
#print axioms Lens.display_cont
#print axioms Lens.lamp_clopen
#print axioms Lens.filter_open
#print axioms Lens.start_cont
#print axioms Lens.outside
#print axioms Lens.at_day
#print axioms Lens.marked
#print axioms Lens.colour
#print axioms Lens.prompted
#print axioms Lens.entry
#print axioms Lens.fixed
#print axioms Lens.all_hues
#print axioms Lens.all_observed
#print axioms Lens.empty_fails
