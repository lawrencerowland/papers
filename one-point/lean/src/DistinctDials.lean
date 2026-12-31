import FixedStart
/-! Distinct regular opens disagree with bounded gaps from every starting point. An analytic-complete set can therefore occur among a continuously parametrised Cantor set of mutually distinguishable diaries. -/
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

def differ (T : X → X) (x : X) (U V : Set X) (t : ℕ) :=
  0 < t ∧ ¬(T^[t] x ∈ U ↔ T^[t] x ∈ V)

theorem regular_gap {U V : Set X} (o : IsOpen U) (h : interior (closure V) = V)
    (w : ¬U ⊆ V) : (U ∩ (closure V)ᶜ).Nonempty := by
  have e : ¬ U ⊆ closure V := fun b => w ((interior_maximal b o).trans h.subset)
  obtain ⟨y,a,b⟩ := not_subset.mp e
  exact ⟨y,a,b⟩

theorem regular_separates [CompactSpace X] (c : Continuous T) (a : Minimal T)
    {U V : Set X} (l : IsOpen U) (p : interior (closure U) = U)
    (w : IsOpen V) (q : interior (closure V) = V) (d : U ≠ V) (x : X) :
    Often (differ T x U V) := by
  by_cases u : U ⊆ V
  · have b := regular_gap w p (fun s => d (Subset.antisymm u s))
    apply (bounded a c x (w.inter isClosed_closure.isOpen_compl) b).weaken
    exact fun _ e => ⟨e.1,fun f => e.2.2 (subset_closure (f.mpr e.2.1))⟩
  have b := regular_gap l q u
  apply (bounded a c x (l.inter isClosed_closure.isOpen_compl) b).weaken
  exact fun _ e => ⟨e.1,fun f => e.2.2 (subset_closure (f.mp e.2.1))⟩

theorem dial_separation {O : Hue → Set Tape} (v : sameEvidence O) (w : allDials O)
    (x : Tape) (e : z ≠ y) : Often (differ nextBit x (O z) (O y)) :=
  regular_separates continuous_next tape_minimal (v.2.1 z).2.1 (v.2.1 z).2.2
    (v.2.1 y).2.1 (v.2.1 y).2.2 (fun b => e (dial_inj w b)) x

theorem distinct_records {O : Hue → Set Tape} (v : sameEvidence O) (w : allDials O)
    (x : Tape) : Injective (fun z => Diary nextBit x (O z)) := by
  intro z y h
  by_contra b
  obtain ⟨t,_,p,e⟩ := (dial_separation v w x b).late 0
  have a : t ∈ Diary nextBit x (O z) ↔ t ∈ Diary nextBit x (O y) := Set.ext_iff.mp h t
  exact e ⟨fun d => (a.mp ⟨p,d⟩).2,fun d => (a.mpr ⟨p,d⟩).2⟩

theorem complete_records {O : Hue → Set Tape} (v : sameEvidence O) (w : allDials O) :
    ∃ x ∈ board, twoForAll O x ∧ ∃ f : Word → Word, Continuous f ∧ Injective f ∧
      (∀ z, days (f z) = Diary nextBit x (O (paintWord z))) ∧
      AnalyticComplete {z | days (f z) ∈ central} := by
  obtain ⟨x,d,b,t⟩ := one_complete_start w
  obtain ⟨g,l,a⟩ := v.2.2.2.2 (P:=Tape) (u:=fun _ => x) continuous_const
    (fun _ => board_aligned d)
  let f := fun z : Word => g (x,paintWord z)
  have m (z) : days (f z) = Diary nextBit x (O (paintWord z)) := a x _
  refine ⟨x,d,b,f,l.comp (continuous_const.prod_mk paint_cont),?_,m,?_⟩
  · intro z y e
    apply paint_inj
    apply distinct_records v w x
    exact (m z).symm.trans ((congrArg days e).trans (m y))
  · simp only [m]
    exact t

end
end Lens

#print axioms Lens.regular_gap
#print axioms Lens.regular_separates
#print axioms Lens.dial_separation
#print axioms Lens.distinct_records
#print axioms Lens.complete_records
