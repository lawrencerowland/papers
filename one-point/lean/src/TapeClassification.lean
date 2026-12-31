import TapePalettes
/-! Exact classification inside a fixed minimal binary subshift, both on a compact panel of dark starts and on the entire dark diary fibre. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set State} {W : Dates} {D : Set Hue}
variable {F : ℕ → Set P} {E : Shade → Set P}

theorem tape_polish : PolishSpace Tape := (Orbit.closed baseTape).polishSpace

theorem exact_tape (v : Continuous j₀) (w : Injective j₀) (h : lawful S) :
    ∃ u : P → Tape, Continuous u ∧ (∀ x, u x ∈ board) ∧
      answers nextBit torch screen u S ∧ sections nextBit torch screen u S := by
  obtain ⟨u,c,e,l,d⟩ := direct_tape v w h.1
  refine ⟨u,c,e,fun q H => ?_,d⟩
  rw [l]
  exact ⟨fun v => v.elim (h.2.1 q H) (by rintro ⟨J,r,d⟩;exact h.2.2 q J H d r),
    fun v => Or.inr ⟨H,v,Subset.rfl⟩⟩

theorem full_lamp {x : Tape} (e : x ∈ strip) : Chorus.found nextBit x torch := by
  apply (Chorus.target continuous_next torch_clopen).mp
  rw [e.2]
  exact torch_day

theorem tape_iff [PolishSpace P] (v : Continuous j₀) (w : Injective j₀) {D : Set Tape}
    (b : board ⊆ D) (l : D ⊆ strip) :
    admits nextBit torch screen D S ↔ lawful S := by
  letI : PolishSpace Tape := tape_polish
  constructor
  · rintro ⟨u,c,e,h⟩
    exact palette_forced continuous_next torch_clopen.1 screen_cont c (fun q => full_lamp (l (e q))) h
  · intro a
    obtain ⟨u,c,e,h,_⟩ := exact_tape v w a
    exact ⟨u,c,fun _ => b (e _),h⟩

theorem tape_law : paletteLaw nextBit torch screen board tapeCalendar := by
  intro P _ _ j v w
  exact ⟨fun _ b l _ => tape_iff v w b l,fun _ => exact_tape v w⟩

theorem tape_cantor (S : Set (Word × Album)) :
    admits nextBit torch screen strip S ↔ lawful S := by
  obtain ⟨j,v,w⟩ := bit_path
  exact tape_iff v w on_board Subset.rfl

theorem tape_baire (S : Set (Baire × Album)) :
    admits nextBit torch screen strip S ↔ lawful S :=
  tape_iff continuous_id injective_id on_board Subset.rfl
end
end Lens

#print axioms Lens.tape_polish
#print axioms Lens.exact_tape
#print axioms Lens.full_lamp
#print axioms Lens.tape_iff
#print axioms Lens.tape_law
#print axioms Lens.tape_cantor
#print axioms Lens.tape_baire
