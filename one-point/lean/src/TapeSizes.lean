import TapeFilters
/-! Every increasing sequence of analytic size tests on one binary system. In the infinite case the display of every carrying set covers all colours. -/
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

theorem tape_must {K : Set Tape} (w : tapeWorks A K)
    (h : ∀ i, HasClique (A i) → x ∈ challenge i) : x ∈ screen '' K := by
  by_contra f
  obtain ⟨V,o,l,e⟩ := exclude (w.2.1.isCompact.image screen_cont).isClosed f
  obtain ⟨i,g,d⟩ := forces_chart (read_tape w) o (fun b => e (b.symm ▸ mem_univ x)) l
  exact e (d (h i g))

theorem tape_full {K : Set Tape} (w : tapeWorks A K) (h : ∀ i, ¬HasClique (A i)) :
    Surjective (fun y : K => screen y.val) := by
  intro x
  obtain ⟨y,b,r⟩ := tape_must (x:=x) w (fun i c => (h i c).elim)
  exact ⟨⟨y,b⟩,r⟩

theorem tape_size (q : HasClique (A (key n))) : finiteTest nextBit (beginTape A) torch n := by
  obtain ⟨s,h⟩ := code_exists q
  have e : dot 0 ∈ challenge (key n) := by rw [indexed];exact has_spots _
  have t := tape_carry h e
  rw [indexed,spots,←range_comp] at t
  refine ⟨_,?_,t⟩
  rintro _ ⟨a,rfl⟩
  exact light_on _ _ _ _

theorem tape_many {y : Fin (n+1) → Tape}
    (q : ∀ i : Fin (n+2), dot i.val ∈ screen '' range y) : False := by
  have b (i : Fin (n+2)) : ∃ j, screen (y j) = dot i.val := by
    obtain ⟨_,⟨j,rfl⟩,l⟩ := q i
    exact ⟨j,l⟩
  choose f e using b
  have v : Injective f := fun i j h =>
    Fin.ext (dot_inj ((e i).symm.trans ((congrArg (screen ∘ y) h).trans (e j))))
  have l := Fintype.card_le_of_injective f v
  simp only [Fintype.card_fin] at l
  omega


theorem tape_limit (w : labelled A F q) (u : Monotone F) (n : ℕ) :
    finiteTest nextBit (beginTape A) torch n ↔ q ∈ F n := by
  constructor
  · rintro ⟨y,e,g⟩
    by_contra h
    apply tape_many (y:=y)
    intro j
    apply tape_must (A:=A) ⟨e,g⟩
    intro i b
    obtain ⟨m,rfl,d⟩ := (w i).mp b
    have t : n < m := lt_of_not_ge fun l => h (u l d)
    rw [indexed]
    exact ⟨⟨j.val,by have := j.isLt;omega⟩,rfl⟩
  exact fun e => tape_size ((w _).mpr ⟨_,rfl,e⟩)

theorem tape_large (w : labelled A F q) (h : ∀ i, q ∉ F i) :
    ∀ K, tapeWorks A K → Surjective (fun y : K => screen y.val) := by
  intro K a
  apply tape_full a
  intro i e
  obtain ⟨m,_,p⟩ := (w i).mp e
  exact h m p

theorem tape_sizes {j : P → Baire} (v : Continuous j) (w : Injective j)
    (u : Monotone F) (a : ∀ n, AnalyticSet (F n)) :
    ∃ f : P → Tape, Continuous f ∧ ∀ x,
      f x ∈ board ∧ f x ∈ strip ∧ Chorus.found nextBit (f x) torch ∧
      (∀ n, finiteTest nextBit (f x) torch n ↔ x ∈ F n) ∧
      ((∀ n, x ∉ F n) → ∀ K ⊆ torch, Chorus.carries nextBit (f x) K →
        Surjective (fun y : K => screen y.val)) := by
  obtain ⟨g,c,t⟩ := tables v w a
  exact ⟨_,begin_cont.comp c,fun x => ⟨mem_range_self _,on_board (mem_range_self _),
    full_lamp (on_board (mem_range_self (g x))),tape_limit (t x) u,fun d K b r => tape_large (t x) d K ⟨b,r⟩⟩⟩

end
end Lens

#print axioms Lens.tape_must
#print axioms Lens.tape_full
#print axioms Lens.tape_size
#print axioms Lens.tape_many
#print axioms Lens.tape_limit
#print axioms Lens.tape_large
#print axioms Lens.tape_sizes
