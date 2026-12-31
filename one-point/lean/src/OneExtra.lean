import AllMinimal
/-! For a certified list section the anchor can add exactly one colour, at will. There is a fixed irredundant copy of the whole chart at every start. -/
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

theorem required_bound (w : certified B s i) (a : z ∈ D) (d : IsClosed D)
    (h : withinRequest B s z D) : requiredColours B B s z ⊆ D := by
  have v := (least_in_section B w z).2 _ (image_subset_range _ D)
    (rank_carries (rank_palette (Or.inl rfl) w a d.isCompact h))
  intro g e
  obtain ⟨x,l,r⟩ := v (mem_image_of_mem _ e)
  have q := congrArg screen r
  rw [own_screen,own_screen] at q
  rwa [q] at l

theorem exact_branch (v : certified B s vault) (w : describes s H) (z : Hue) :
    requiredColours B B s z = insert z (spanOf H) := by
  apply Subset.antisymm
  · apply required_bound v (mem_insert _ _) (by rw [insert_eq];exact isClosed_singleton.union isClosed_closure)
    intro n
    obtain ⟨m,t⟩ := varying_row w n
    refine ⟨m,fun l b => ?_⟩
    by_cases a : issue l = vault
    · obtain ⟨i,r⟩ := t l b
      exact ⟨_,mem_insert_of_mem _ (begins H i),by rw [vault_signal v.1 a,sub_sub_cancel,r]⟩
    · exact ⟨_,mem_insert _ _,by rw [quiet v.1 a,sub_zero]⟩
  · refine insert_subset (anchor_required _ _ _ _) (closure_minimal ?_ (required_closed _ _ _ _))
    rintro _ ⟨i,rfl⟩
    apply late_forced
    intro n m
    obtain ⟨l,r⟩ := correct_row w i n
    obtain ⟨k,a,b,e,_,_⟩ := later vault i 0 0 (l+m)
    exact ⟨k,by omega,by rw [vault_signal v.1 b,sub_sub_cancel,r k (by omega) e]⟩

theorem entire_challenge (p' : pick s i) (A B : Bank) (z : Hue) :
    challenge i ⊆ requiredColours A B s z := by
  intro g w
  apply late_forced
  intro n m
  obtain ⟨j,r,l⟩ := approximates n w
  obtain ⟨k,a,b,_,_,e⟩ := later i 0 0 j m
  have v : request (lit B s z) k = z - sample j := by
    rw [request,b,e,if_pos ⟨rfl,p',r⟩];rfl
  exact ⟨k,a,by rw [v,sub_sub_cancel,l]⟩

theorem universal_minimal :
    ∃ g : Hue → Tape, Continuous g ∧ LeftInverse screen g ∧ range g ⊆ torch ∧
      ∀ A, irredundant nextBit (beginTape A) (range g) := by
  obtain ⟨j,b⟩ := named isClopen_univ
  have h : HasClique (allGraph j) :=
    ⟨univ,fun n => ⟨n,mem_univ _,le_rfl⟩,fun _ _ _ _ _ => rfl⟩
  obtain ⟨s,v⟩ := code_exists h
  refine ⟨_,lit_cont allGraph s 0,own_screen _ _ _,range_subset_iff.mpr (light_on _ _ _),
    fun A => ?_⟩
  have e : requiredColours A allGraph s 0 = univ :=
    eq_univ_of_univ_subset (by rw [← b];exact (included j).trans (entire_challenge v.1 _ _ _))
  have r := plan_irredundant A v 0
  rwa [minimalPlan,e,image_univ] at r
end
end Lens

#print axioms Lens.required_bound
#print axioms Lens.exact_branch
#print axioms Lens.entire_challenge
#print axioms Lens.universal_minimal
