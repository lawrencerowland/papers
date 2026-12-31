import TapeClassification
/-! Every fixed clopen refinement on the tape can be tested by the same graph programme. -/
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

def screened (V : Shade) := torch ∩ screen ⁻¹' V
def tapeYes (A : Bank) (V : Shade) := Diary nextBit (beginTape A) (screened V) ∈ central

theorem screen_test (o : IsClopen V) :
    tapeYes A V ↔ available nextBit torch screen (beginTape A) V := by
  rw [tapeYes,screened,Chorus.target continuous_next (torch_clopen.inter (o.preimage screen_cont))]
  constructor
  · rintro ⟨K,b,e⟩
    exact ⟨_,fun x j => (b j).1,e,image_subset_iff.mpr fun x j => (b j).2⟩
  · rintro ⟨K,b,e,l⟩
    exact ⟨_,fun x j => ⟨b j,l (mem_image_of_mem _ j)⟩,e⟩

theorem forces_chart (h : readable A W D) (o : IsClopen V) (q : V ≠ univ) (l : D ⊆ V) :
    ∃ i, HasClique (A i) ∧ challenge i ⊆ V := by
  obtain ⟨n,b⟩ := resolution o
  obtain ⟨R,y,d⟩ := h n
  have t : R 0 ⊆ take n '' V := by rw [d];exact image_mono l
  have r : R 0 ≠ univ := fun g => q (eq_univ_of_forall fun _ =>
    return_from b (t (by rw [g];exact mem_univ _)))
  obtain ⟨C,m,u,f,p⟩ := most y
  have e := (root y p).1
  rcases u with ⟨c,B,s,z⟩
  change c = true at e
  subst c
  change ∀ t ∈ W, compatible R (lit B s z) f C t at p
  obtain rfl := agree_bank y p m r
  obtain ⟨i,v⟩ := keep_choosing y p
  exact ⟨i,⟨_,v.2⟩,fun _ a => return_from b (t (requires_chart y p m v.1 (mem_image_of_mem _ a)))⟩

theorem tape_claim (o : IsClopen V) (q : V ≠ univ) (e : tapeYes A V) :
    ∃ i, HasClique (A i) ∧ challenge i ⊆ V := by
  obtain ⟨K,u,w,d⟩ := (screen_test o).mp e
  exact forces_chart (read_tape ⟨u,w⟩) o q d

theorem tape_carry (h : certified A s i) (e : z ∈ challenge i) :
    Chorus.carries nextBit (beginTape A) (litTape A s z '' challenge i) :=
  transmitted (timed_palette (Or.inl rfl) h e (compact_challenge _)
    (fun _ => ⟨0,fun l _ => ⟨_,use_chart h.1 e A l,rfl⟩⟩)) (compact_challenge _)

theorem same_tests (a : ¬HasClique (A vault)) (o : IsClopen V) : tapeYes A V ↔ yes A V := by
  rw [all_questions A o a]
  constructor
  · exact fun h => or_iff_not_imp_left.mpr fun q => tape_claim o q h
  rintro (rfl|⟨i,h,d⟩)
  · simp only [tapeYes,screened,preimage_univ,inter_univ]
    exact Chorus.enough continuous_next torch_clopen.2 (full_lamp (on_board (mem_range_self A)))
  obtain ⟨s,b⟩ := code_exists h
  obtain ⟨z,t⟩ := filled i (by rintro rfl;exact a h)
  apply (screen_test o).mpr
  refine ⟨_,(image_subset_range _ _).trans (range_subset_iff.mpr (light_on _ _ _)),tape_carry b t,?_⟩
  rintro _ ⟨_,⟨x,c,rfl⟩,rfl⟩
  rw [own_screen]
  exact d c

theorem no_reserve (a : legitimate A) : ¬HasClique (A vault) := by
  intro h
  have w := a _ h
  simp [ask,vault] at w

theorem tape_correct (r : obeys E) (x : P) (b : ∀ i, HasClique (A i) ↔ x ∈ E (ask i))
    (o : IsClopen V) : tapeYes A V ↔ x ∈ E V :=
  (same_tests (no_reserve (based r x b)) o).trans (correct r x b o)
end
end Lens

#print axioms Lens.screen_test
#print axioms Lens.forces_chart
#print axioms Lens.tape_claim
#print axioms Lens.tape_carry
#print axioms Lens.same_tests
#print axioms Lens.no_reserve
#print axioms Lens.tape_correct
