import AllOrNone
/-! Each single clopen observation is a binary minimal subshift. All the starting words have precisely the same finite factors. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {E : Shade → Set P}

def flashes (V : Shade) (x : State) : Word := fun i => decide (step^[i] x ∈ filterBy V)
def words (V : Shade) := range (flashes V)
def initial (V : Shade) := flashes V (init stock)

theorem flashes_cont (o : IsClopen V) : Continuous (flashes V) :=
  continuous_pi fun i => (chooseBit (lamp_clopen.inter (o.preimage display_cont))).comp (step_cont.iterate i)

theorem flashes_at (V : Shade) (u : Tag) (t : ℕ) :
    flashes V (init u) t = true ↔ clear (reel u t) ∧ (reel u t).2.2 ∈ V := by
  rw [flashes,decide_eq_true_eq,prompted]

theorem word_days (V : Shade) (x : State) : days (flashes V x) = Diary step x (filterBy V) := by
  ext t
  simp only [days,Diary,flashes,mem_setOf,decide_eq_true_eq]

theorem flashes_start (V : Shade) (A : Bank) : flashes V (start A) 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact outside A ((flashes_at _ _ _).mp h).1

theorem filter_word (A : Bank) (V : Shade) : flashes V (start A) ∈ DC ↔ yes A V := by
  rw [DC,mem_setOf,word_days];rfl

theorem advance_word (V : Shade) (x : State) (t i : ℕ) :
    flashes V (step^[t] x) i = flashes V x (t+i) := by
  simp only [flashes,←iterate_add_apply,Nat.add_comm i t]

theorem words_closed (o : IsClopen V) : IsClosed (words V) :=
  (isCompact_range (flashes_cont o)).isClosed

theorem same_blocks (o : IsClopen V) (x y : State) (k : ℕ) :
    Often (fun t => ∀ i < k, flashes V x (t+i) = flashes V y i) := by
  have b := (PiNat.isOpen_cylinder _ (flashes V y) k).preimage (flashes_cont o)
  apply (bounded minimal step_cont x b ⟨y,PiNat.self_mem_cylinder _ _⟩).weaken
  rintro t ⟨_,h⟩ i p'
  rw [←advance_word]
  exact h _ p'

theorem uniform (o : IsClopen V) (x : State) : Uniform (flashes V x) := same_blocks o x x

theorem binary_system (o : IsClopen V) (x : State) : words V = Orbit.sub (flashes V x) := by
  ext w
  constructor
  · rintro ⟨y,rfl⟩ k
    obtain ⟨t,_,q⟩ := (same_blocks o x y k).late 0
    exact ⟨t,fun i b => (q i b).symm⟩
  · intro h
    rw [←(words_closed o).closure_eq]
    apply mem_closure_iff.mpr
    intro D b w'
    obtain ⟨U,⟨a,n,rfl⟩,q,r⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).mem_nhds_iff.mp
      (b.mem_nhds w')
    obtain ⟨t,h'⟩ := h n
    refine ⟨_,r ?_,mem_range_self (step^[t] x)⟩
    rw [←PiNat.mem_cylinder_iff_eq.mp q]
    intro i d
    exact (advance_word V x t i).trans (h' i d).symm

end
end Lens

#print axioms Lens.flashes_cont
#print axioms Lens.flashes_at
#print axioms Lens.word_days
#print axioms Lens.flashes_start
#print axioms Lens.filter_word
#print axioms Lens.advance_word
#print axioms Lens.words_closed
#print axioms Lens.same_blocks
#print axioms Lens.uniform
#print axioms Lens.binary_system
