import CarryingSize
/-! The same dates work at every precision. At each such date keep all colours actually displayed there. At zero use the comparison set alone. -/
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

def commonTimes (A : Bank) (K : Set State) :=
  insert 0 (Chorus.move step (start A) K lamp)

def observations (A : Bank) (K : Set State) (n t : ℕ) :=
  take n '' (display '' (step^[t] '' (K ∪ {x | x = start A ∧ 0 < t})))

theorem initial_set (A : Bank) (K : Set State) (n : ℕ) :
    observations A K n 0 = take n '' (display '' K) := by simp [observations]

theorem schedule (w : works A K) (n : ℕ) :
    supported A (observations A K n) (commonTimes A K) := by
  refine ⟨mem_insert _ _,?_,?_⟩
  · intro d h L
    let I := (Finset.range L).filter (fun t => t ∈ commonTimes A K)
    let U := fun i => lamp ∩ (take n ∘ display) ⁻¹' (observations A K n i)
    have o (i) : IsOpen (U i) :=
      lamp_clopen.2.inter ((isOpen_discrete _).preimage ((take_cont _).comp display_cont))
    let V := lamp ∩ ⋂ i ∈ I, step^[i] ⁻¹' U i
    have l : IsOpen V := lamp_clopen.2.inter
      (isOpen_biInter_finset fun i _ => (o i).preimage (step_cont.iterate i))
    have b : K ⊆ V := by
      intro y q
      refine ⟨w.1 q,mem_iInter₂.mpr fun i a => ⟨?_,?_⟩⟩
      · rcases (Finset.mem_filter.mp a).2 with rfl|u
        · exact w.1 q
        · exact u.2.2 y q
      · exact mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (Or.inl q)))
    apply (Chorus.multiples step_cont w.2 l b h).weaken
    rintro t ⟨v,p',q,r⟩
    refine ⟨v,fun i e a => ?_⟩
    have j : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e,a⟩
    have f (x : State) (g : step^[t] x ∈ V) : step^[t+i] x ∈ U i := by
      rw [Nat.add_comm,iterate_add_apply]
      exact mem_iInter₂.mp g.2 i j
    refine ⟨Or.inr ⟨by omega,(f _ q).1,fun y y' => (f y (r y y')).1⟩,?_⟩
    rintro _ ⟨_,⟨_,⟨y,en,rfl⟩,rfl⟩,rfl⟩
    rcases en with e|⟨rfl,_⟩
    · exact (f _ (r _ e)).2
    · exact (f _ q).2
  · intro t b h
    have v := (show t = 0 ∨ t ∈ Chorus.move step (start A) K lamp from b).resolve_left h.ne'
    refine ⟨(marked _ _).mp v.2.1,?_⟩
    rw [←colour]
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (Or.inr ⟨rfl,h⟩)))
end
end Lens

#print axioms Lens.initial_set
#print axioms Lens.schedule
