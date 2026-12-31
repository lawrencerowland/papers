import LeftIdeals

/-! Simultaneous thickness produces one ideal before any idempotent is selected. -/
namespace Inside
noncomputable section
open Set Function Filter Classical
attribute [local instance] Ultrafilter.addSemigroup

variable {A B H : Days} {L : Set Beta}

def intervals (H : Days) :=
  ∀ k N : ℕ, ∃ a : ℕ, N < a ∧ ∀ t : ℕ+, a ≤ t.val → t.val < a+k → t ∈ H

theorem intervals_iff : intervals H ↔ Thick H := by
  constructor
  · intro h F
    obtain ⟨a,u,g⟩ := h (F.sup PNat.val+1) 0
    refine ⟨⟨a,u⟩,fun i v => g _ ?_ ?_⟩
    · exact Nat.le_add_left a i.val
    have b : i.val ≤ F.sup PNat.val := Finset.le_sup (f:=PNat.val) v
    change i.val+a < a+_
    omega
  intro h k n
  let f : ℕ → ℕ+ := fun i => ⟨n+i+1,by omega⟩
  obtain ⟨t,p⟩ := h ((Finset.range k).image f)
  refine ⟨n+1+t.val,by omega,fun u a b => ?_⟩
  let j := u.val-(n+1+t.val)
  have e : f j + t = u := by
    apply Subtype.ext
    change n+j+1+t.val = u.val
    dsimp only [j]
    omega
  rw [← e]
  exact p _ (Finset.mem_image_of_mem f (Finset.mem_range.mpr (by dsimp only [j]; omega)))

theorem together {ι : Type} (E : ι → Days)
    (h : ∀ F : Finset ι, Thick (⋂ i ∈ F, E i)) :
    ∃ L, minimalLeft L ∧ ∀ q ∈ L, ∀ i, E i ∈ q := by
  let U : ι × ℕ+ → Set Beta := fun a => {q | {t | a.2+t ∈ E a.1} ∈ q}
  have z (F : Finset (ι × ℕ+)) : (Set.univ ∩ ⋂ i ∈ F, U i).Nonempty := by
    obtain ⟨t,x⟩ := h (F.image Prod.fst) (F.image Prod.snd)
    refine ⟨pure t,mem_univ _,mem_iInter₂.mpr fun i v => ?_⟩
    exact mem_iInter₂.mp (x _ (Finset.mem_image_of_mem Prod.snd v))
      i.1 (Finset.mem_image_of_mem Prod.fst v)
  obtain ⟨q,_,g⟩ := isCompact_univ.inter_iInter_nonempty U
    (fun _ => ultrafilter_isClosed_basic _) z
  obtain ⟨L,b,c⟩ := choose_minimal (full_image q).1
  refine ⟨L,c,fun r a i => ?_⟩
  obtain ⟨p,rfl⟩ := b a
  exact convention.mpr (Filter.eventually_of_forall fun n => mem_iInter.mp g (i,n))

theorem along_one (h : Thick H) : ∃ L, minimalLeft L ∧ ∀ q ∈ L, H ∈ q := by
  have v (F : Finset Unit) : Thick (⋂ _i ∈ F, H) := by
    intro G
    obtain ⟨t,g⟩ := h G
    exact ⟨t,fun i p => mem_iInter₂.mpr fun _ _ => g i p⟩
  obtain ⟨L,l,g⟩ := together (fun _ : Unit => H) v
  exact ⟨L,l,fun q c => g q c ()⟩

theorem strong_along (a : Strong A) : Along A := by
  intro H t
  obtain ⟨L,l,g⟩ := along_one t
  obtain ⟨p,r,e,m⟩ := a L l
  exact ⟨L,l,p,r,e,inter_mem m (g p r)⟩

theorem along_central (a : Along A) : Central A := by
  have h : Thick univ := fun _ => ⟨1,fun _ _ => trivial⟩
  simpa only [Set.inter_univ] using a univ h

end
end Inside

#print axioms Inside.intervals_iff
#print axioms Inside.together
#print axioms Inside.along_one
#print axioms Inside.strong_along
#print axioms Inside.along_central
