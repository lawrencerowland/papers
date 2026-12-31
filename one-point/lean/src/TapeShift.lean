import BitStream
/-! The carrier and its marked copies live in one minimal binary subshift. The coding is continuous on the distinguished starting words. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {α β : Reel}

def baseTape := stream (reel stock)
abbrev Tape := Orbit.Phase baseTape
abbrev nextBit := @Orbit.step baseTape

theorem stretch {Q : ℕ → Prop} (w : Often fun t => Q (5*t)) : Often Q := by
  obtain ⟨h,e⟩ := w
  refine ⟨5*h+5,fun n => ?_⟩
  obtain ⟨t,a,b,u⟩ := e (n/5+1)
  exact ⟨5*t,by omega,by omega,u⟩

def rotated (v : Tag) (g : Hue) : Reel := fun i => turn 0 g (reel v i)

theorem copies_tape (v : Tag) (g : Hue) (k : ℕ) :
    Often (fun t => ∀ i < k, baseTape (t+i) = stream (rotated v g) i) := by
  apply stretch
  apply (repeats_hue stock v g k).weaken
  rintro t ⟨_,d,_,q,a⟩ i b
  rw [baseTape,stream_shift _ d q b]
  apply stream_fit _ b
  intro j r
  rw [shift]
  exact a j (r.trans (grows k))

theorem tape_uniform : Uniform baseTape := by
  intro k
  apply (copies_tape stock 0 k).weaken
  intro t b i r
  rw [b i r]
  have d : rotated stock 0 = reel stock := funext fun _ => plain _
  rw [d];rfl

theorem tape_minimal : Minimal nextBit := Orbit.minimal tape_uniform
theorem continuous_next : Continuous nextBit := Orbit.cont _

theorem in_tape (v : Tag) (g : Hue) : stream (rotated v g) ∈ Orbit.sub baseTape := by
  intro n
  obtain ⟨t,_,b⟩ := (copies_tape v g n).late 0
  exact ⟨t,fun i r => (b _ r).symm⟩

def beginTape (A : Bank) : Tape := by
  refine ⟨stream (reel (dark A)),?_⟩
  have d : rotated (dark A) 0 = reel (dark A) := funext fun _ => plain _
  rw [←d]
  exact in_tape _ _

def litTape (A : Bank) (s : Word) (z g : Hue) : Tape :=
  ⟨stream (copyOf A s z g),in_tape _ _⟩

theorem begin_cont : Continuous beginTape :=
  (stream_cont.comp (continuous_subtype_val.comp start_cont)).subtype_mk _

theorem lit_cont (A : Bank) (s : Word) (z : Hue) : Continuous (litTape A s z) :=
  (stream_cont.comp (continuous_subtype_val.comp (home_colour A s z))).subtype_mk _
end
end Lens

#print axioms Lens.stretch
#print axioms Lens.copies_tape
#print axioms Lens.tape_uniform
#print axioms Lens.tape_minimal
#print axioms Lens.continuous_next
#print axioms Lens.in_tape
#print axioms Lens.begin_cont
#print axioms Lens.lit_cont
