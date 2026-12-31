import CompareStarts
import OneBit
/-! Raw binary records determine all compact comparison questions up to precisely the discrepancies which are not piecewise syndetic. A separating family of clopen readings also suffices. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {w : Word} {x y : Orbit.Phase w} {A : Dates}
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {T : X → X}
variable {a b : X} {ι : Type} {Y : ι → Set X}


theorem quiet_iff : ¬ PS A ↔ ∀ d, Often (fun t => 0 < t ∧ ∀ i ≤ d, t+i ∉ A) := by
  refine ⟨fun h d => ?_,fun h => quiet_not_ps fun d => (h d).weaken fun _ e => e.2⟩
  by_contra e
  unfold Often at e
  push_neg at e
  apply h
  refine ⟨d,fun m L => ?_⟩
  obtain ⟨s,b⟩ := e (m+1+L)
  refine ⟨s+m+1,by omega,fun j u v => ?_⟩
  have e' := b j (by omega) (by omega)
  by_contra r
  exact e' ⟨by omega,fun i l u' => r ⟨j+i,u',by omega,by omega⟩⟩

theorem disagreement (m : Minimal (@Orbit.step w)) :
    Chorus.carries Orbit.step x {y} ↔ ¬ PS {t | x.val t ≠ y.val t} := by
  constructor
  · intro h
    have v : Continuous (fun u : Orbit.Phase w => u.val 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    have o : IsOpen (singleLight w true) := (isOpen_discrete ({true} : Set Bool)).preimage v
    intro s
    apply rare_mismatch (Orbit.cont _) m o h
    apply s.up
    intro t g
    change x.val t ≠ y.val t at g
    change ¬ ((Orbit.step^[t] x).val 0 = true ↔ (Orbit.step^[t] y).val 0 = true)
    rw [Orbit.evaluate,Orbit.evaluate,Nat.add_zero]
    cases a : x.val t <;> cases b : y.val t <;> simp_all
  intro h
  apply Chorus.singleton_back (Orbit.cont _) m
  intro E o r
  let D (i : ℕ) := {u : Orbit.Phase w × Orbit.Phase w | u.1.val i ≠ u.2.val i}
  have p (i) : IsOpen (D i) := isOpen_ne_fun
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  have q : Eᶜ ⊆ ⋃ i, D i := by
    rintro ⟨u,v⟩ z
    have a : u.val ≠ v.val := fun d => z (by rw [Subtype.ext d];exact r _)
    exact mem_iUnion.mpr (Function.ne_iff.mp a)
  obtain ⟨s,d⟩ := o.isClosed_compl.isCompact.elim_finite_subcover D p q
  apply (quiet_iff.mp h (s.sup id)).weaken
  rintro t ⟨b,l⟩
  refine ⟨b,by_contra fun e => ?_⟩
  obtain ⟨i,a,v⟩ := mem_iUnion₂.mp (d e)
  apply l i (Finset.le_sup (f:=id) a)
  change (Orbit.step^[t] x).val i ≠ (Orbit.step^[t] y).val i at v
  rwa [Orbit.evaluate,Orbit.evaluate] at v

theorem all_comparisons (m : Minimal (@Orbit.step w)) :
    (∀ K, Chorus.carries Orbit.step x K ↔ Chorus.carries Orbit.step y K) ↔
      ¬ PS {t | x.val t ≠ y.val t} := by
  rw [← disagreement m]
  exact ⟨fun h => (h _).mpr (carries_self (Orbit.cont _) m _),
    fun h => (identical_plans (Orbit.cont _) m).mp h⟩


theorem raw_questions (m : Minimal (@Orbit.step w)) :
    (∀ U, IsOpen U → ∀ H, observes Orbit.step y U H ↔ observes Orbit.step x U H) ↔
      ¬ PS {t | x.val t ≠ y.val t} :=
  (same_questions (Orbit.cont _) m).trans (all_comparisons m)

theorem separating_opens (c : Continuous T) (m : Minimal T) (o : ∀ i, IsOpen (Y i))
    (s : ∀ u v, u ≠ v → ∃ i, u ∈ Y i ∧ v ∉ closure (Y i)) :
    Chorus.carries T a {b} ↔ ∀ i, ¬ PS {t | T^[t] a ∈ Y i ∧ T^[t] b ∉ Y i} := by
  refine ⟨fun h i p => rare_mismatch c m (o i) h (p.up (fun _ e k => e.2 (k.mp e.1))),?_⟩
  intro h
  apply Chorus.singleton_back c m
  intro E e r
  let D (i : ι) := (Y i) ×ˢ (closure (Y i))ᶜ
  have p (i) : IsOpen (D i) := (o i).prod isClosed_closure.isOpen_compl
  have q : Eᶜ ⊆ ⋃ i, D i := by
    rintro ⟨u,v⟩ z
    exact mem_iUnion.mpr (s u v (fun d => z (by rw [d];exact r _)))
  obtain ⟨l,d⟩ := e.isClosed_compl.isCompact.elim_finite_subcover D p q
  let A (i : ι) := {t | T^[t] a ∈ Y i ∧ T^[t] b ∉ Y i}
  have w : ¬PS (⋃ i ∈ (l : Set ι), A i) := by
    intro b
    obtain ⟨i,_,v⟩ := PS.finite_union l.finite_toSet b
    exact h i v
  apply (quiet_iff.mp w 0).weaken
  rintro t ⟨b',u⟩
  refine ⟨b',by_contra fun j => ?_⟩
  obtain ⟨i,a',v⟩ := mem_iUnion₂.mp (d j)
  exact u 0 le_rfl (mem_iUnion₂.mpr ⟨i,a',v.1,fun w' => v.2 (subset_closure w')⟩)
end
end Lens

#print axioms Lens.quiet_iff
#print axioms Lens.disagreement
#print axioms Lens.all_comparisons
#print axioms Lens.raw_questions
#print axioms Lens.separating_opens
