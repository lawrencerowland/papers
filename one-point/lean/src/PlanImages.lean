import OneExtra
/-! Exact palette images of the irredundant plans, including plans that have a strictly smaller successful palette elsewhere. -/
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

def displayedPlan (x : Tape) (D : Shade) :=
  ∃ K ⊆ torch, irredundant nextBit x K ∧ screen '' K = D

theorem common_plan (A : Bank) : displayedPlan (beginTape A) univ := by
  obtain ⟨g,_,v,l,w⟩ := universal_minimal
  exact ⟨_,l,w A,eq_univ_of_forall fun x => ⟨g x,mem_range_self _,v x⟩⟩

theorem graph_branch (a : IsClosed C) (r : depicts C j₀ S)
    (b : certified (deposit (Nodes.graph C (j₀ q))) s i) :
    i = vault ∧ ∃ H, (q,H) ∈ S ∧ describes s H := by
  obtain rfl := exceptional (G:=Nodes.graph C (j₀ q)) (i:=i) ⟨_,b.2⟩
  have d := b.2
  rw [deposited] at d
  obtain ⟨y,p,l⟩ := branch_of a d
  obtain ⟨H,m,v⟩ := r.1 _ _ p
  exact ⟨rfl,H,m,along d l v⟩

theorem plan_images (a : IsClosed C) (r : depicts C j₀ S) :
    displayedPlan (beginTape (deposit (Nodes.graph C (j₀ q)))) D ↔
      D = univ ∨ ∃ (H : Album) (z : Hue), (q,H) ∈ S ∧ D = insert z (spanOf H) := by
  let A := deposit (Nodes.graph C (j₀ q))
  constructor
  · rintro ⟨K,l,w,rfl⟩
    obtain ⟨B,s,z,i,b,rfl⟩ := all_minimal.mp ⟨l,w⟩
    rw [plan_spectrum]
    by_cases e : B = A
    · subst B
      obtain ⟨rfl,H,h,t⟩ := graph_branch a r b
      exact Or.inr ⟨H,z,h,exact_branch b t z⟩
    · exact Or.inl (other_bank e s z)
  · rintro (rfl|⟨H,z,h,rfl⟩)
    · exact common_plan _
    obtain ⟨y,p,l⟩ := r.2 _ _ h
    obtain ⟨s,d,g,v⟩ := select_branch p vault
    have w : certified A s vault := ⟨d,by dsimp only [A];rwa [deposited]⟩
    exact ⟨_,plan_light _ _ _ _,plan_irredundant A w z,
      (plan_spectrum _ _ _ _).trans (exact_branch w (along g v l) z)⟩

theorem dense_list : spanOf sample = univ := by
  apply eq_univ_of_forall
  intro x
  apply all_digits isClosed_closure
  intro n
  obtain ⟨i,v⟩ := sampled n x
  exact ⟨_,begins sample i,v⟩
end
end Lens

#print axioms Lens.common_plan
#print axioms Lens.graph_branch
#print axioms Lens.plan_images
#print axioms Lens.dense_list
