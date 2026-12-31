import ApproachingMarks
/-! Alternate two clopen colour rules on complementary sets of layers. A point of the common cut counts as lit just when both rules say so. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}
variable {r : ℕ → ℕ} {I J : Dates}
variable {D E : Shade}

def switchLamp (r : ℕ → ℕ) (I : Dates) (D E : Shade) :=
  screened (D ∩ E) ∪ (layers r I ∩ screened D) ∪ (layers r Iᶜ ∩ screened E)

theorem switch_symm (r : ℕ → ℕ) (I : Dates) (D E : Shade) :
    switchLamp r I D E = switchLamp r Iᶜ E D := by
  rw [switchLamp,switchLamp,compl_compl,inter_comm E D,union_right_comm]

theorem switch_open (r : ℕ → ℕ) (I : Dates) (a : IsClopen D) (b : IsClopen E) :
    IsOpen (switchLamp r I D E) :=
  ((screen_closed_open (a.inter b)).2.union
    ((layers_open _ _).inter (screen_closed_open a).2)).union
      ((layers_open _ _).inter (screen_closed_open b).2)

theorem switch_sub (r : ℕ → ℕ) (I : Dates) (D E : Shade) :
    switchLamp r I D E ⊆ screened (D ∪ E) := by
  rintro y ((u|u)|u)
  · exact ⟨u.1,Or.inl u.2.1⟩
  · exact ⟨u.2.1,Or.inl u.2.2⟩
  · exact ⟨u.2.1,Or.inr u.2.2⟩

theorem switch_initial (r : ℕ → ℕ) (I : Dates) (D E : Shade) (b : x ∈ alignedStarts) :
    x ∈ switchLamp r I D E ↔ x ∈ screened (D ∩ E) := by
  refine ⟨?_,fun q => Or.inl (Or.inl q)⟩
  rintro ((q|q)|q)
  · exact q
  · exact ((all_outside _ _ q.1).2 b).elim
  · exact ((all_outside _ _ q.1).2 b).elim

theorem left_part (r : ℕ → ℕ) (I : Dates) (D E : Shade) :
    layers r I ∩ screened D ⊆ switchLamp r I D E := fun _ q => Or.inl (Or.inr q)

theorem switch_layer (g : StrictMono r) (w : x ∈ layers r I) :
    x ∈ switchLamp r I D E ↔ x ∈ screened D := by
  refine ⟨?_,fun q => left_part _ _ _ _ ⟨w,q⟩⟩
  rintro ((q|q)|q)
  · exact ⟨q.1,q.2.1⟩
  · exact q.2
  · exact (Set.disjoint_left.mp (separate_layers g disjoint_compl_right) w q.1).elim

theorem closed_layer (g : StrictMono r) (b : IsClopen D)
    (w : x ∈ layers r I) (v : x ∈ closure (switchLamp r I D E)) :
    x ∈ screened D :=
  closure_minimal (show layers r I ∩ switchLamp r I D E ⊆ screened D from
    fun _ q => (switch_layer g q.1).mp q.2) (screen_closed_open b).1
      ((layers_open r I).inter_closure ⟨w,v⟩)

theorem initial_limit (a : reachesEverywhere r) (w : I.Infinite) (b : IsClopen D)
    (v : x ∈ alignedStarts) (t : x ∈ screened D) :
    x ∈ closure (switchLamp r I D E) := by
  have h := (screen_closed_open b).2.inter_closure
    (show x ∈ screened D ∩ closure (layers r I) from ⟨t,a _ w ⟨t.1,v⟩⟩)
  rw [inter_comm] at h
  exact closure_mono (left_part _ _ _ _) h

theorem switch_limit (a : reachesEverywhere r) (w : I.Infinite) (j : Iᶜ.Infinite)
    (b : IsClopen D) (d : IsClopen E) (v : x ∈ alignedStarts) :
    x ∈ closure (switchLamp r I D E) ↔ x ∈ screened (D ∪ E) := by
  refine ⟨fun e => closure_minimal (switch_sub _ _ _ _) (screen_closed_open (b.union d)).1 e,?_⟩
  rintro ⟨t,l|l⟩
  · exact initial_limit a w b v ⟨t,l⟩
  · rw [switch_symm]
    exact initial_limit a j d v ⟨t,l⟩

theorem interior_both (g : StrictMono r) (a : reachesEverywhere r) (w : I.Infinite)
    (b : IsClopen D) (q : x ∈ litCut) (v : x ∈ interior (closure (switchLamp r I D E))) :
    x ∈ screened D := by
  by_contra l
  have o : IsOpen (interior (closure (switchLamp r I D E)) ∩ (screened D)ᶜ) :=
    isOpen_interior.inter (screen_closed_open b).1.isOpen_compl
  obtain ⟨y,⟨u,e⟩,p⟩ := mem_closure_iff.mp (a _ w q) _ o ⟨v,l⟩
  exact e (closed_layer g b p (interior_subset u))

end
end Lens

#print axioms Lens.switch_symm
#print axioms Lens.switch_open
#print axioms Lens.switch_sub
#print axioms Lens.switch_initial
#print axioms Lens.left_part
#print axioms Lens.switch_layer
#print axioms Lens.closed_layer
#print axioms Lens.initial_limit
#print axioms Lens.switch_limit
#print axioms Lens.interior_both
