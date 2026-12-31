import SecondEvidence
import BranchLists
/-! At a sufficiently deep return, a section containing the wrong branch necessarily loses a point of the marked region. The stage at which failure is forced depends only on the two branch codes. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {n i j m k t : ℕ} {g h y z w : Hue} {D E : Shade}
variable (key₀ : Word)
variable [Layout] {x v : Tape} {A B : Bank} {s : Word} {K J U V : Set Tape} {r : ℕ → ℕ}
variable {v₀ : Hue}


theorem phase_two (b : x ∈ cut 2) :
    phaseScreen x 0 = screen x 0 ∧ phaseScreen x 1 = screen x 1 :=
  ⟨phase_here (cut_down (by decide) b),phase_here b⟩

theorem displace_zero {d : Hue} (h : ∀ g ∈ spanOf (branchList z y), g+d ∈ rule₀ ∪ rule₁) :
    d 0 = 0 ∧ d 1 = 0 := by
  have a : 1 + d 0 = 0 ∨ 0 + d 1 = 0 := h _ (begins _ 0)
  have b : 0 + d 0 = 0 ∨ 1 + d 1 = 0 := h _ (begins _ 1)
  have c : 0 + d 0 = 0 ∨ 0 + d 1 = 0 := h _ (branch_face _ _ 0)
  simp only [zero_add] at a b c
  rcases c with v|v
  · exact ⟨v,a.resolve_left (by rw [v,add_zero];exact one_ne_zero)⟩
  · exact ⟨b.resolve_right (by rw [v,add_zero];exact one_ne_zero),v⟩

theorem blocked_face (d f : Hue) (a : d 0 = 0 ∧ d 1 = 0)
    (j : ∀ k ≥ m, placeOf y k ≠ placeOf w k) :
    ∃ g ∈ spanOf (branchList z y), g+d ∈ rule₀ ∩ rule₁ ∧
      (g+d) 2 = 1 ∧ (g+d) 3 = 1 ∧ (∀ k ≥ m, (g+d) (placeOf w k) = 1) ∧
      (∀ i, watchSlot i → g i = f i) := by
  let u := fun i => if watchSlot i then f i else 1 - d i
  refine ⟨_,branch_face z y u,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · change (0:Digit) + d 0 = 0
    rw [zero_add,a.1]
  · change (0:Digit) + d 1 = 0
    rw [zero_add,a.2]
  · rw [Pi.add_apply,face_small (by decide) (by decide)]
    simp only [u,if_neg (show ¬watchSlot 2 by unfold watchSlot;omega)]
    exact sub_add_cancel _ _
  · rw [Pi.add_apply,face_small (by decide) (by decide)]
    simp only [u,if_neg (show ¬watchSlot 3 by unfold watchSlot;omega)]
    exact sub_add_cancel _ _
  · intro k h
    rw [Pi.add_apply,face_other _ (j k h)]
    have p : ¬ watchSlot (placeOf w k) := by unfold watchSlot placeOf;omega
    simp only [u,if_neg p,sub_add_cancel]
  intro i l
  have p : placeOf y (placeLevel i) ≠ i := by
    unfold watchSlot at l
    unfold placeOf
    omega
  have k : ¬ i < 2 := by unfold watchSlot at l;omega
  simp only [freeFace,if_neg k,if_neg p,u,if_pos l]

theorem blocked_high (b : 2 ≤ m) (h : ∀ g ∈ spanOf (branchList z y),
    nextBit^[t] (litTape B s w g) ∈ cut m ∩ secondTarget key₀ r z v₀)
    (j : ∀ k ≥ m, placeOf y k ≠ placeOf (keyed v₀) k) : False := by
  obtain ⟨d,p⟩ := section_add B s w t
  have a : ∀ g ∈ spanOf (branchList z y), g+d ∈ rule₀ ∪ rule₁ := by
    intro g l
    obtain ⟨q,r'⟩ := phase_two (cut_down b (h g l).1)
    have e := (window_bound _ _ _ _ (h g l).2.1).2
    rw [← p]
    change phaseScreen _ 0 = 0 ∨ phaseScreen _ 1 = 0
    rw [q,r']
    exact e
  obtain ⟨f₀,b₀⟩ := reserve_appointment key₀ B s w t
  obtain ⟨g,l,u,v,d₁,k,k₀⟩ := blocked_face (z:=z) d f₀ (displace_zero a) j
  obtain ⟨c,i,o⟩ := h g l
  obtain ⟨q,r'⟩ := phase_two (cut_down b c)
  have f : nextBit^[t] (litTape B s w g) ∈ (markedPart key₀) := by
    refine ⟨⟨(window_bound _ _ _ _ i).1,?_⟩,?_⟩
    · change screen _ 0 = 0 ∧ screen _ 1 = 0
      rw [← q,← r',p g]
      exact u
    · rw [p g]
      exact ⟨v,d₁,b₀ g k₀⟩
  obtain ⟨n,i',k',v',s'⟩ := o.resolve_left (fun l => l f)
  have e : m < n := lt_of_not_ge (fun l => i' (cut_down l c))
  exact s' ((congrFun (p g) _).trans (k _ (e.le.trans v')))


theorem forced_branch {L : Set Tape} (a : x ∈ board) (h : Chorus.carries nextBit x K)
    (p : approaches nextBit K (secondTarget key₀ r z v₀)) (l : L ⊆ K)
    (e : irredundant nextBit x L) (b : L ⊆ torch)
    (v : spanOf (branchList z y) ⊆ screen '' L) : y = keyed v₀ := by
  by_contra d
  obtain ⟨n,f⟩ := place_diff d
  obtain ⟨A,rfl⟩ := a
  obtain ⟨C,s,w,i,_,rfl⟩ := all_minimal.mp ⟨b,e⟩
  rw [plan_spectrum] at v
  obtain ⟨t,⟨_,_,u⟩,r'⟩ := entry_multiple continuous_next (second_opens key₀ _ _ _) h p
    isOpen_univ (subset_univ _) (clock_pos (n+2))
  apply blocked_high key₀ (t:=t) (z:=z) (r:=r) (B:=C) (s:=s) (w:=w) (v₀:=v₀)
    (show 2 ≤ n+2 by omega) _ (fun k q => f k (by omega))
  intro g m
  exact ⟨(read_cut (lit_aligned _ _ _ _) _ _).mpr r',(u _ (l (mem_image_of_mem _ (v m)))).2⟩
end
end Lens

#print axioms Lens.phase_two
#print axioms Lens.displace_zero
#print axioms Lens.blocked_face
#print axioms Lens.blocked_high
#print axioms Lens.forced_branch
