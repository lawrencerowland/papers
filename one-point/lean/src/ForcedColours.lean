import DoubleTransfer
import SectionPress
/-! The complete set of required colours of a section as seen from a dark start. Long displacements force those points even on a competing subcomparison. -/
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

def requiredColours (A B : Bank) (s : Word) (z : Hue) : Shade :=
  {g | displaced A (lit B s z) (z-g)}

theorem long_seen (d : displaced A u h) (n : ℕ) : shiftSeen A u (take n h) := by
  intro m
  obtain ⟨t,b⟩ := d n (m+1)
  refine ⟨t+1,fun i a => ⟨by omega,?_⟩⟩
  have r := b (1+i) (by omega) u h ⟨rfl,rfl⟩
  rw [← add_assoc,read_turn] at r
  exact congrArg (fun p : Bool × Digit × Chips n => p.2.2) r

theorem anchor_required (A B : Bank) (s : Word) (z : Hue) :
    z ∈ requiredColours A B s z := by
  intro n m
  obtain ⟨t,b⟩ := neutral_runs A n m
  exact ⟨t,fun i h u g q => b i h u g (q.2.trans (sub_self _))⟩

theorem required_closed (A B : Bank) (s : Word) (z : Hue) :
    IsClosed (requiredColours A B s z) := by
  apply isClosed_of_closure_subset
  intro y e n m
  obtain ⟨x,j,w⟩ := mem_closure_iff.mp e _
    ((isOpen_discrete {take n y}).preimage (take_cont n))
    (show y ∈ (take n) ⁻¹' {take n y} from mem_singleton _)
  change take n x = take n y at j
  obtain ⟨t,r⟩ := w n m
  refine ⟨t,fun i a u h b => ?_⟩
  obtain ⟨rfl,rfl⟩ := b
  exact (r i a _ _ ⟨rfl,rfl⟩).trans (preserve rfl (by rw [map_sub,map_sub,j]))

theorem pair_flip (x y : Hue) : x-y = y-x := by
  funext i
  exact (by decide : ∀ a b : Digit, a-b=b-a) (x i) (y i)

theorem required_inside (h : tapeWorks A K) :
    ∃ (B : Bank) (s : Word) (z : Hue) (i : ℕ), certified B s i ∧
      litTape B s z '' requiredColours A B s z ⊆ K := by
  obtain ⟨B,s,z,i,p,l⟩ := fixed_section h
  refine ⟨B,s,z,i,p,?_⟩
  rintro _ ⟨g,b,rfl⟩
  apply (undressed _ _ _ _).mp
  rw [pair_flip]
  exact l _ b

theorem required_below (e : K ⊆ range (litTape B s z))
    (w : Chorus.carries nextBit (beginTape A) K) :
    litTape B s z '' requiredColours A B s z ⊆ K := by
  rintro _ ⟨g,b,rfl⟩
  exact mark_required w e (long_seen b)
end
end Lens

#print axioms Lens.long_seen
#print axioms Lens.anchor_required
#print axioms Lens.required_closed
#print axioms Lens.pair_flip
#print axioms Lens.required_inside
#print axioms Lens.required_below
