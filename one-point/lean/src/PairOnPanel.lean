import MeetingWords
/-! The test by pairs for finite plans in every system extends to all compact plans in this lamp, for starts on the panel. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set Tape} {W : Dates} {D : Set Hue}
variable {c d e : Hue × Hue} {O : Set Tape}

theorem proximal_shift (b : displaced A (lit B s z) (z-g)) :
    meetAt nextBit (beginTape A) (litTape B s z g) := by
  apply tape_meet.mpr
  intro n
  obtain ⟨m,q⟩ := repeats_hue stock stock 0 n
  obtain ⟨t,d⟩ := b n (m+n)
  obtain ⟨v,a,r,_,u,_,l,_⟩ := q t
  refine ⟨5*v,fun i w => ?_⟩
  change stream (reel (dark A)) _ = stream (copyOf B s z g) _
  rw [stream_shift _ u l w,stream_shift _ u l w]
  apply stream_fit _ w
  intro j e
  have h := d (v+j-t) (by omega) _ _ ⟨rfl,rfl⟩
  rw [Nat.add_sub_of_le (by omega : t ≤ v+j)] at h
  rw [shift,shift,copyOf]
  have k := preserve (b:=0) (f:=g-z) (g:=g-z) h rfl
  rw [k,turn_twice,add_zero,sub_add_sub_cancel,sub_self,plain]

theorem sections_far (m : g ≠ h) (B : Bank) (s : Word) (z : Hue) :
    Often (fun t => (litTape B s z g).val t ≠ (litTape B s z h).val t) := by
  obtain ⟨i,w⟩ := Function.ne_iff.mp m
  obtain ⟨l,q⟩ := repeats_hue stock stock 0 (i+1)
  refine ⟨5*l+5*p i+8,fun n => ?_⟩
  obtain ⟨t,a,d,_,v,_⟩ := q (n/5+1)
  refine ⟨5*t+(5*p i+3),by omega,?_,fun b => ?_⟩
  · omega
  have e : screen (nextBit^[5*t] (litTape B s z g)) i =
      screen (nextBit^[5*t] (litTape B s z h)) i := by
    rw [screen,screen,nextBit,Orbit.evaluate,Orbit.evaluate,b]
  rw [read_colour (x:=litTape B s z g) (α:=copyOf B s z g) rfl v,read_colour (x:=litTape B s z h) (α:=copyOf B s z h) rfl v] at e
  simp only [copyOf,turn,Pi.add_apply,Pi.sub_apply,add_right_inj,sub_left_inj] at e
  exact w e

theorem compact_pair_test (l : K ⊆ torch) (q : Chorus.carries nextBit (beginTape A) K) :
    irredundant nextBit (beginTape A) K ↔
      (∀ y ∈ K, meetAt nextBit (beginTape A) y) ∧ separateOn nextBit K := by
  refine ⟨fun h => ?_,fun h => essential_by_pairs continuous_next q h.1 h.2⟩
  obtain ⟨B,s,z,_,_,rfl⟩ := all_minimal.mp ⟨l,h⟩
  constructor
  · rintro _ ⟨g,b,rfl⟩
    exact proximal_shift b
  · rintro p v _ ⟨g,_,rfl⟩ _ ⟨f,_,rfl⟩ e
    by_cases b : g = f
    · rw [b]
    · exact (separated_bits ⟨p,v,e⟩ (sections_far b B s z)).elim
end
end Lens

#print axioms Lens.proximal_shift
#print axioms Lens.sections_far
#print axioms Lens.compact_pair_test
