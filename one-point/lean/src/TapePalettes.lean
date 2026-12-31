import TapeDiary
/-! No new palette can be obtained by moving to binary words. Every legal section of compact colours is realised on the tape, including exact copies of all larger closed sets. -/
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

theorem tape_section (b : depicts C j₀ S) (e : (q,H) ∈ S) :
    ∃ f : Hue → Tape, Continuous f ∧ LeftInverse screen f ∧ range f ⊆ torch ∧
    ∀ V, IsClosed V → spanOf H ⊆ V →
      Chorus.carries nextBit (beginTape (deposit (Nodes.graph C (j₀ q)))) (f '' V) := by
  obtain ⟨y,r,h⟩ := b.2 _ _ e
  obtain ⟨s,d,w,p⟩ := select_branch r vault
  let A := deposit (Nodes.graph C (j₀ q))
  have g : certified A s vault := ⟨d,by dsimp only [A];rwa [deposited]⟩
  refine ⟨_,lit_cont A s (H 0),own_screen _ _ _,range_subset_iff.mpr (light_on _ _ _),
    fun V a z => transmitted (timed_palette (Or.inl rfl) g (z (begins H 0)) a.isCompact ?_) a.isCompact⟩
  intro k
  obtain ⟨m,t⟩ := varying_row (along w p h) k
  refine ⟨m,fun l v => ?_⟩
  by_cases j : issue l = vault
  · obtain ⟨i,c⟩ := t l v
    exact ⟨_,z (begins H i),by rw [vault_signal d j,sub_sub_cancel,c]⟩
  · exact ⟨_,z (begins H 0),by rw [quiet d j,sub_zero]⟩

theorem permitted_tape (a : IsClosed C) (r : depicts C j₀ S) :
    available nextBit torch screen (beginTape (deposit (Nodes.graph C (j₀ q)))) D ↔
      D = univ ∨ ∃ H, (q,H) ∈ S ∧ spanOf H ⊆ D := by
  constructor
  · rintro ⟨K,w,h,l⟩
    by_cases b : screen '' K = univ
    · exact Or.inl (Subset.antisymm (subset_univ _) (b ▸ l))
    · obtain ⟨H,e,u⟩ := recover_data a r (read_tape ⟨w,h⟩)
        (h.1.isCompact.image screen_cont).isClosed b
      exact Or.inr ⟨_,e,u.trans l⟩
  · rintro (rfl|⟨H,e,u⟩)
    · obtain ⟨g,_,_,l,t⟩ := common_section
      exact ⟨_,l,t _,subset_univ _⟩
    · obtain ⟨f,_,h,l,w⟩ := tape_section r e
      refine ⟨_,(image_subset_range _ _).trans l,w _ isClosed_closure Subset.rfl,?_⟩
      rintro _ ⟨_,⟨z,p,rfl⟩,rfl⟩
      rw [h z];exact u p

theorem direct_tape (v : Continuous j₀) (w : Injective j₀) (a : AnalyticSet S) :
    ∃ u : P → Tape, Continuous u ∧ (∀ q, u q ∈ board) ∧
      (∀ q D, available nextBit torch screen (u q) D ↔
        D = univ ∨ ∃ H, (q,H) ∈ S ∧ spanOf H ⊆ D) ∧
      sections nextBit torch screen u S := by
  obtain ⟨C,d,b⟩ := depict v w a
  exact ⟨_,begin_cont.comp (deposit_cont.comp ((continuous_graph C).comp v)),fun _ => mem_range_self _,
    fun _ _ => permitted_tape d b,fun _ _ => tape_section b⟩
end
end Lens

#print axioms Lens.tape_section
#print axioms Lens.permitted_tape
#print axioms Lens.direct_tape
