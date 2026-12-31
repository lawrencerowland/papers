import AudibleLimits
/-! An exact list of the inclusion-minimal comparisons in the lamp for every bank. Each is the least comparison within its own section, and every successful plan contains one. -/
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

def minimalPlan (A B : Bank) (s : Word) (z : Hue) :=
  litTape B s z '' requiredColours A B s z

theorem plan_light (A B : Bank) (s : Word) (z : Hue) :
    minimalPlan A B s z ⊆ torch :=
  (image_subset_range _ _).trans (range_subset_iff.mpr (light_on _ _ _))

theorem plan_spectrum (A B : Bank) (s : Word) (z : Hue) :
    screen '' minimalPlan A B s z = requiredColours A B s z := by
  rw [minimalPlan,image_image]
  simp only [own_screen,setOf_mem_eq,image_id']

theorem plan_exact (A : Bank) (w : certified B s i) (z : Hue) :
    preciseRank (beginTape A) (minimalPlan A B s z) ∧
      everyRank (beginTape A) (minimalPlan A B s z) := by
  have l : A = B ∨ requiredColours A B s z = univ :=
    or_iff_not_imp_left.mpr fun q => other_bank (Ne.symm q) s z
  exact ⟨precise_palette l w (anchor_required _ _ _ _) (track_requests _ _ _ _),
    rank_palette l w (anchor_required _ _ _ _) (required_closed _ _ _ _).isCompact
      (track_requests _ _ _ _)⟩

theorem least_in_section (A : Bank) (w : certified B s i) (z : Hue) :
    Chorus.carries nextBit (beginTape A) (minimalPlan A B s z) ∧
      ∀ K ⊆ range (litTape B s z), Chorus.carries nextBit (beginTape A) K →
        minimalPlan A B s z ⊆ K :=
  ⟨rank_carries (plan_exact A w z).2,fun _ b h => required_below b h⟩

theorem plan_irredundant (A : Bank) (w : certified B s i) (z : Hue) :
    irredundant nextBit (beginTape A) (minimalPlan A B s z) :=
  ⟨(least_in_section A w z).1,fun _ d h =>
    Subset.antisymm d (required_below (d.trans (image_subset_range _ _)) h)⟩

theorem all_minimal :
    K ⊆ torch ∧ irredundant nextBit (beginTape A) K ↔
    ∃ (B : Bank) (s : Word) (z : Hue) (i : ℕ), certified B s i ∧ K = minimalPlan A B s z := by
  constructor
  · rintro ⟨l,b⟩
    obtain ⟨B,s,z,i,q,d⟩ := required_inside (A:=A) ⟨l,b.1⟩
    exact ⟨B,s,z,i,q,(b.2 _ d (plan_irredundant A q z).1).symm⟩
  · rintro ⟨B,s,z,i,q,rfl⟩
    exact ⟨plan_light _ _ _ _,plan_irredundant A q z⟩

theorem marked_exact (l : K ⊆ torch) :
    Chorus.found nextBit (beginTape A) K ↔
      ∃ (B : Bank) (s : Word) (z : Hue) (i : ℕ), certified B s i ∧ minimalPlan A B s z ⊆ K := by
  constructor
  · rintro ⟨J,g,h⟩
    obtain ⟨B,s,z,i,q,d⟩ := required_inside (A:=A) ⟨g.trans l,h⟩
    exact ⟨B,s,z,i,q,d.trans g⟩
  · rintro ⟨B,s,z,i,q,d⟩
    exact ⟨_,d,(plan_irredundant A q z).1⟩

theorem one_per_colour (l : K ⊆ torch) (v : irredundant nextBit (beginTape A) K) :
    InjOn screen K := by
  obtain ⟨B,s,z,_,_,rfl⟩ := all_minimal.mp ⟨l,v⟩
  rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ w
  rw [own_screen,own_screen] at w
  rw [w]
end
end Lens

#print axioms Lens.plan_light
#print axioms Lens.plan_spectrum
#print axioms Lens.plan_exact
#print axioms Lens.least_in_section
#print axioms Lens.plan_irredundant
#print axioms Lens.all_minimal
#print axioms Lens.marked_exact
#print axioms Lens.one_per_colour
