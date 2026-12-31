import SecondLaw
/-! Exact answer to the compact question. Extract the particular smaller carrier inside the proposed one before ruling out its code. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {S : Set (P × Album)} {j : P → Baire}
variable {q : P} {H : Album} {n m k i : ℕ} {D E : Shade}
variable (key₀ : Word)
variable [Layout] {x : Tape} {u : P → Tape}
variable {a : Profile P} {B : ℕ → Set (P × Hue)}
variable {R : Set (P × Hue)} {z y : Hue} {r : ℕ → ℕ}
variable {X : Type} [TopologicalSpace X] {T : X → X} {f : P → X} {O : Hue → Set X}
variable {w : P → Tape}
variable {C : Set (P × Hue × Hue)} {l b : Hue} {V : Hue → Hue → Set X}
variable {K L : Set Tape}


def admitsBase (a : Profile P) (B : ℕ → Set (P × Hue)) :=
  ∀ q z H, (q,H) ∈ pricedDials a (unavoidable a B) B → fitsDial H z → (q,z) ∈ unavoidable a B

theorem base_deduction (d : dialCostLaw a (unavoidable a B) B)
    (v : indexedMenu (dialCatalogue a (unavoidable a B)) w)
    (g : indexedMenu (pricedDials a (unavoidable a B) B) u) : admitsBase a B := by
  intro q z H e t
  exact (same_date_answer d v g q z).mp ((fits_any g q z).mpr ⟨_,e,t⟩)

theorem branch_date (d : largeSteps r) (h : secondLaw a R B C)
    (f : admitsBase a B) (g : indexedMenu (branchMenu a R B C) u)
    (s : ∀ q, dialReady (u q)) (q : P) (z l : Hue) :
    Diary nextBit (u q) (secondTarget key₀ r z l) ∈ central ↔ (q,z) ∈ R := by
  rw [second_diary key₀ _ _ _ (g.1 q).1.1,dialTarget,
    dial_criterion d first_rules.1 first_rules.2 (allowance_closed z) (allowance_in z)
      (allowance_out z) (s q),fits_any g]
  constructor
  · rintro ⟨H,v,p⟩
    rcases branch_lookup.mp v with b|⟨y,t,rfl⟩|⟨y,z',t,rfl⟩
    · exact forced_subset h.first (f _ _ _ b p)
    · exact branch_identity p ▸ t
    · exact branch_identity p ▸ h.below _ _ _ t
  intro t
  exact ⟨_,branch_lookup.mpr (Or.inr (Or.inl ⟨z,t,rfl⟩)),Or.inr (Or.inr (branch_allowed _ _))⟩

theorem one_list (g : indexedMenu S u) (h : Chorus.carries nextBit (u q) K)
    (d : K ⊆ screened rule₀ ∨ K ⊆ screened rule₁ ∨ K ⊆ screened (allowance z)) :
    ∃ H, (q,H) ∈ S ∧ spanOf H ⊆ screen '' K ∧ fitsDial H z := by
  have l : K ⊆ torch := by rcases d with a|a|a <;> exact fun _ b => (a b).1
  have p : screen '' K ⊆ rule₀ ∨ screen '' K ⊆ rule₁ ∨ screen '' K ⊆ allowance z := by
    rcases d with a|a|a
    · exact Or.inl (image_subset_iff.mpr fun _ b => (a b).2)
    · exact Or.inr (Or.inl (image_subset_iff.mpr fun _ b => (a b).2))
    · exact Or.inr (Or.inr (image_subset_iff.mpr fun _ b => (a b).2))
  have w : screen '' K ≠ univ := by
    intro b
    rw [b] at p
    rcases p with v|v|v
    · exact proper_rules.2.2.1 (univ_subset_iff.mp v)
    · exact proper_rules.2.2.2 (univ_subset_iff.mp v)
    · exact allowance_proper _ (univ_subset_iff.mp v)
  have e : Chorus.found nextBit (u q) (screened (screen '' K)) :=
    ⟨K,fun _ b => ⟨l b,mem_image_of_mem _ b⟩,h⟩
  obtain ⟨H,b,t⟩ := ((g.2.1 _ _).mp e).resolve_left w
  have a : range H ⊆ screen '' K := subset_closure.trans t
  refine ⟨_,b,t,?_⟩
  rcases p with v|v|v
  · exact Or.inl (a.trans v)
  · exact Or.inr (Or.inl (a.trans v))
  · exact Or.inr (Or.inr (a.trans v))

theorem branch_answer (d : largeSteps r) (h : secondLaw a R B C)
    (f : admitsBase a B) (g : indexedMenu (branchMenu a R B C) u) (q : P) (z l : Hue) :
    compactEntry nextBit (u q) (secondTarget key₀ r z l) ↔ (q,z,l) ∈ C := by
  have a := (g.1 q).1.1
  constructor
  · rintro ⟨K,b,p,r'⟩
    have t : K ⊆ torch := b.trans ((same_outer key₀ r z l).subset.trans (dial_closure_in _ _ _ _))
    obtain ⟨J,i,m,s⟩ := side_subplan d first_rules.1 first_rules.2 (allowance_in z)
      (allowance_closed z) (board_aligned a) (second_opens key₀ _ _ _) (inter_subset_left _ _) t p r'
    obtain ⟨H,j,y,v⟩ := one_list g m.1 s
    rcases branch_lookup.mp j with k|⟨z',_,rfl⟩|⟨z',w',c,rfl⟩
    · exact h.forced _ _ _ (f _ _ _ k v)
    · obtain rfl := branch_identity v
      exact (no_key _ (forced_branch key₀ a p r' i m (i.trans t) y).symm).elim
    · obtain rfl := branch_identity v
      exact keyed_inj (forced_branch key₀ a p r' i m (i.trans t) y) ▸ c
  intro b
  apply matched_enters key₀ d a
  exact (g.2.1 _ _).mpr (Or.inr ⟨_,branch_lookup.mpr (Or.inr (Or.inr ⟨z,l,b,rfl⟩)),
    subset_inter (closure_minimal (branch_allowed _ _) (allowance_closed _))
      (branch_locked _ _)⟩)
end
end Lens

#print axioms Lens.base_deduction
#print axioms Lens.branch_date
#print axioms Lens.one_list
#print axioms Lens.branch_answer
