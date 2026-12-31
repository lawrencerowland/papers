import PayForCopies
/-! Any proposed set must supply all the different marks of a generating scheme. Thus the price cannot be understated. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X Y : Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
variable {T : Y → Y} {v : P → Y} {L : Set Y} {c : Y → X}
variable {q : P} {j : P → Baire} {n m : ℕ} {y : ℕ → X} {D : Set X}
variable {S : Set (P × (ℕ → X))} {F : ℕ → Set (P × (ℕ → X))}
variable [Layout] {f : Hue → X × Hue} {u : P → Tape} {b : Word} {K : Set Tape}

def readValue (f : Hue → X × Hue) := Prod.fst ∘ decoded f
def lenient (b : Word) (f : Hue → X × Hue) (D : Set X) :=
  torch ∩ ((sealedPart b)ᶜ ∪ readValue f ⁻¹' D)

theorem count_marks {x : Fin (n+1) → X} {z : Fin (m+1) → X × Hue}
    (a : range (cyclical (numberedTuple x)) ⊆ range z) : n ≤ m := by
  rw [cyclical,(cycle_all _).range_comp] at a
  choose g h using fun i => a (mem_range_self i)
  have t : Injective g := fun i j e =>
    Fin.ext (dot_inj (congrArg Prod.snd ((h i).symm.trans ((congrArg z e).trans (h j)))))
  have w := Fintype.card_le_of_injective g t
  simp only [Fintype.card_fin] at w
  omega

theorem endless_marks {z : Fin (m+1) → X × Hue} (y : ℕ → X) :
    ¬range (numbered y) ⊆ range z := by
  intro a
  let x := fun i : Fin (m+2) => y i.val
  have h : m+1 ≤ m := count_marks (x:=x) (z:=z) (by
    rintro _ ⟨i,rfl⟩
    exact a (mem_range_self (cycleIndex (m+1) i).val))
  omega

theorem includes_marks (a : labelledLists (addRow b j) u f (priced S F))
    (d : K ⊆ lenient b f D) (r : Chorus.carries nextBit (u q) K) :
    ∃ z, (q,z) ∈ priced S F ∧ range z ⊆ decoded f '' K ∧ ∀ i, (z i).1 ∈ D := by
  obtain ⟨z,w,k⟩ := a.1 _ K (fun _ p => (d p).1) r
  refine ⟨z,w,k.trans (drop_label _ _ _ _),fun i => ?_⟩
  obtain ⟨t,⟨l,g,e⟩,v⟩ := k (mem_range_self i)
  rw [← v]
  exact (d l).2.resolve_left fun h => h ⟨(d l).1,e,labelled_row g⟩

theorem full_price [T1Space X] (h : jointLaw S F) (a : labelledLists (addRow b j) u f (priced S F))
    (r : Chorus.found nextBit (u q) (lenient b f (spread y))) : (q,y) ∈ S := by
  obtain ⟨K,d,m⟩ := r
  obtain ⟨z,e,_,w⟩ := includes_marks a d m
  rcases price_cases e with ⟨x,l,rfl⟩|⟨n,x,l,rfl⟩
  · exact h.2.2.1 _ _ _ (closure_minimal (range_subset_iff.mpr w) isClosed_closure) l
  · exact h.2.2.1 _ _ _ (closure_minimal (range_subset_iff.mpr w) isClosed_closure)
      ((h.2.2.2.2 n).2.1 l)

theorem short_price (h : jointLaw S F) (a : labelledLists (addRow b j) u f (priced S F))
    (r : finiteTest nextBit (u q) (lenient b f (spread y)) m) : (q,y) ∈ F m := by
  obtain ⟨z,d,r⟩ := r
  obtain ⟨g,e,k,w⟩ := includes_marks a d r
  rw [← range_comp] at k
  rcases price_cases e with ⟨x,_,rfl⟩|⟨n,x,l,rfl⟩
  · exact (endless_marks x k).elim
  · refine h.2.2.2.1 (count_marks k) (((h.2.2.2.2 n).2.2 _ _).mpr ⟨x,?_,l⟩)
    rintro _ ⟨i,rfl⟩
    obtain ⟨t,rfl⟩ := cycle_all n i
    exact w t
end
end Lens

#print axioms Lens.count_marks
#print axioms Lens.endless_marks
#print axioms Lens.includes_marks
#print axioms Lens.full_price
#print axioms Lens.short_price
