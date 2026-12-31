import DialAnswers
/-! On starts at the common cut even the positive binary diary varies continuously with both settings. The necessary analytic bound holds for every jointly open family. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}
variable {X : Type} [TopologicalSpace X] {T : X → X} {f : P → X} {O : Hue → Set X}

def jointLight {Y : Type} [TopologicalSpace Y] (U : Hue → Set Y) :=
  IsOpen {b : Hue × Y | b.2 ∈ U b.1}

theorem misses_open (b : largeSteps r) :
    ∃ V : Set (Hue × Tape), IsOpen V ∧
      ∀ z x, x ∉ alignedStarts → ((z,x) ∈ V ↔ x ∉ dialTarget r z) := by
  let G (n : ℕ) := {p : Hue × Tape | p.2 ∈ layer r n ∩
      screened (dialRule rule₀ rule₁ (allowance p.1) n)}
  let L := (Prod.snd : Hue × Tape → Tape) ⁻¹' torchᶜ
  let V := ⋃ n, (Prod.snd ⁻¹' layer r n) ∩ (G n)ᶜ
  have o : IsOpen V := isOpen_iUnion fun n =>
    ((layer_clopen _ n).2.preimage continuous_snd).inter (dial_joint _ n).1.isOpen_compl
  refine ⟨L ∪ V,(torch_clopen.1.isOpen_compl.preimage continuous_snd).union o,fun z x v => ?_⟩
  constructor
  · rintro (h|h) w
    · exact h (window_bound _ _ _ _ w).1
    obtain ⟨n,g,l⟩ := mem_iUnion.mp h
    exact l ⟨g,(layer_at b.2.1 (allowance_in z) g).mp w⟩
  · intro h
    by_cases q : x ∈ torch
    · obtain ⟨n,p⟩ := at_some_layer b q v
      exact Or.inr (mem_iUnion.mpr ⟨n,p,fun f => h (Or.inr (mem_iUnion.mpr ⟨n,f⟩))⟩)
    · exact Or.inl q

theorem continuous_diary (b : largeSteps r) (c : Continuous u)
    (l : ∀ q, u q ∈ alignedStarts) :
    ∃ w : P × Hue → Word, Continuous w ∧
      ∀ q z, days (w (q,z)) = Diary nextBit (u q) (dialTarget r z) := by
  let H := fun t : ℕ => {p : P × Hue | t ∈ Diary nextBit (u p.1) (dialTarget r p.2)}
  have h (t) : IsClopen (H t) := by
    by_cases e : t = 0
    · rw [show H t = ∅ by ext v;simp [H,e,Diary]]
      exact ⟨isClosed_empty,isOpen_empty⟩
    have d := Nat.pos_of_ne_zero e
    let f := fun p : P × Hue => (p.2,nextBit^[t] (u p.1))
    have g : Continuous f := continuous_snd.prod_mk ((continuous_next.iterate _).comp
      (c.comp continuous_fst))
    obtain ⟨V,o,v⟩ := misses_open b
    have s : (H t)ᶜ = f ⁻¹' V := by
      ext p
      exact (show (¬(0 < t ∧ nextBit^[t] (u p.1) ∈ dialTarget r p.2)) ↔ _ by
        rw [and_iff_right d]
        exact (v _ _ (cut_transverse (l _) t d)).symm)
    have j : H t = f ⁻¹' {p : Hue × Tape | p.2 ∈ dialTarget r p.1} := by
      ext p
      exact and_iff_right d
    exact ⟨isOpen_compl_iff.mp (s.symm ▸ o.preimage g),j.symm ▸ (dial_open _).preimage g⟩
  refine ⟨fun p n => decide (p ∈ H n),continuous_pi fun n => chooseBit (h n),fun q z => ?_⟩
  ext i
  simp [days,H,Diary]

theorem joint_bound [PolishSpace P] (c : Continuous T) (d : Continuous f)
    (o : jointLight O) :
    AnalyticSet {p : P × Hue | Diary T (f p.1) (O p.2) ∈ central} := by
  letI : MeasurableSpace (P × Hue) := borel _
  letI : BorelSpace (P × Hue) := ⟨rfl⟩
  refine analytic_dates (R:=fun p : P × Hue => Diary T (f p.1) (O p.2)) (fun t p => ?_)
  let g := fun a : P × Hue => (a.2,T^[t] (f a.1))
  have v : Continuous g := continuous_snd.prod_mk ((c.iterate _).comp (d.comp continuous_fst))
  have h : {a : P × Hue | t ∈ Diary T (f a.1) (O a.2)} = g ⁻¹' {a | a.2 ∈ O a.1} := by
    ext y
    exact and_iff_right p
  rw [h]
  exact (IsOpen.preimage v o).measurableSet.analyticSet

end
end Lens

#print axioms Lens.misses_open
#print axioms Lens.continuous_diary
#print axioms Lens.joint_bound
