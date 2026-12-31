import PhaseScreen
/-! At every single date, the phase-adjusted reading on any full marked section is a translate of the colour parameter. -/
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
variable {w₀ y₁ x₁ : Tape}

theorem phase_translate (B : Bank) (s : Word) (z g : Hue) (t : ℕ) :
    phaseScreen (nextBit^[t] (litTape B s z g)) =
      phaseScreen (nextBit^[t] (litTape B s z z)) + (g-z) := by
  funext i
  let k := atCut (i+1) (nextBit^[t] (litTape B s z z))
  have h : nextBit^[k+t] (litTape B s z z) ∈ cut (i+1) := by
    rw [iterate_add_apply]
    exact Nat.find_spec (cut_hit _ _)
  obtain ⟨u,e⟩ := (read_cut (lit_aligned _ _ _ _) _ _).mp h
  rw [clockSize,Nat.mul_assoc] at e
  have d := dvd_mul_right (p (i+1)) u
  rw [Pi.add_apply,phaseScreen,phaseScreen,restartAt,restartAt,
    aligned_wait (lit_aligned B s z g) (lit_aligned B s z z),← iterate_add_apply,
    ← iterate_add_apply,e,read_colour (x:=litTape B s z g) (α:=copyOf B s z g) rfl d,
    read_colour (x:=litTape B s z z) (α:=copyOf B s z z) rfl d]
  simp only [copyOf,turn,sub_self,add_zero,Pi.add_apply]

theorem phase_unique (B : Bank) (s : Word) (z : Hue) (t : ℕ) :
    Bijective (fun g => phaseScreen (nextBit^[t] (litTape B s z g))) := by
  constructor
  · intro a b e
    dsimp only at e
    rw [phase_translate _ _ _ a,phase_translate _ _ _ b] at e
    exact sub_left_inj.mp (add_left_cancel e)
  intro a
  refine ⟨(a-phaseScreen (nextBit^[t] (litTape B s z z)))+z,?_⟩
  dsimp only
  rw [phase_translate B s z (_+z) t,add_sub_cancel_right,add_comm,sub_add_cancel]

def blockedBank : Bank := fun _ _ _ => false

theorem no_success (b : certified B s i) : B ≠ blockedBank := by
  intro e
  obtain ⟨a,f,_⟩ := b.2.1 0
  obtain ⟨j,r,h⟩ := b.2.1 (a+1)
  have := b.2.2 a f j r h
  rw [e] at this
  exact Bool.noConfusion this

theorem full_subplan (h : K ⊆ torch) (e : Chorus.carries nextBit (beginTape blockedBank) K) :
    ∃ B s z, range (litTape B s z) ⊆ K := by
  obtain ⟨J,d,b⟩ := pare e
  obtain ⟨B,s,z,i,v,r⟩ := all_minimal.mp ⟨d.trans h,b⟩
  rw [r,minimalPlan,other_bank (no_success v),image_univ] at d
  exact ⟨_,_,_,d⟩

theorem full_every_time (h : K ⊆ torch) (e : Chorus.carries nextBit (beginTape blockedBank) K)
    (t : ℕ) (a : Hue) : ∃ y ∈ K, phaseScreen (nextBit^[t] y) = a := by
  obtain ⟨B,s,z,r⟩ := full_subplan h e
  obtain ⟨g,b⟩ := (phase_unique B s z t).2 a
  exact ⟨_,r (mem_range_self g),b⟩
end
end Lens

#print axioms Lens.phase_translate
#print axioms Lens.phase_unique
#print axioms Lens.no_success
#print axioms Lens.full_subplan
#print axioms Lens.full_every_time
