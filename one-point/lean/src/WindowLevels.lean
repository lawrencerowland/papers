import ClopenContrast
/-! A fixed schedule has room to read the first n colour digits on its nth layer. Two infinite classes of layers use fixed rules, the remaining ones approximate a closed palette. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable [Layout] {k l i j t n m a : ℕ} {x y z : Tape} {K U V : Set Tape} {A B : Bank}
variable {r : ℕ → ℕ} {I J : Dates}
variable {D E : Shade}
variable {M N : Shade} {F : ℕ → Shade}

def shadeNear (n : ℕ) (M : Shade) := (take n) ⁻¹' (take n '' M)

theorem near_clopen (n : ℕ) (M : Shade) : IsClopen (shadeNear n M) :=
  ⟨(isClosed_discrete _).preimage (take_cont _),(isOpen_discrete _).preimage (take_cont _)⟩

theorem sits_near (n : ℕ) (M : Shade) : M ⊆ shadeNear n M :=
  fun _ b => mem_image_of_mem _ b

theorem near_digits (h : n ≤ m) (M : Shade) : take n '' shadeNear m M ⊆ take n '' M := by
  rintro _ ⟨y,⟨z,b,g⟩,rfl⟩
  exact ⟨_,b,lower h g⟩

def largeSteps (r : ℕ → ℕ) :=
  r 0 = 0 ∧ StrictMono r ∧ reachesEverywhere r ∧ ∀ n, 5*p (n+1)+4 < r (n+1)

theorem wide_clock : ∃ r, largeSteps r := by
  obtain ⟨L,l⟩ := approach_cut
  obtain ⟨r,e,g,b⟩ := long_steps fun n k => L n k + (5*p (n+1)+4)
  exact ⟨r,e,g,l _ (fun n => (Nat.le_add_right _ _).trans_lt (b n)),
    fun n => (Nat.le_add_left _ _).trans_lt (b n)⟩

def thirdRule (D E M : Shade) (n : ℕ) := (D ∪ E) ∩ shadeNear n M
def dialRule (D E M : Shade) (n : ℕ) : Shade :=
  if n ∈ share 0 then D else if n ∈ share 1 then E else thirdRule D E M n

def dialLamp (r : ℕ → ℕ) (D E M : Shade) :=
  screened (D ∩ E) ∪ ⋃ n, layer r n ∩ screened (dialRule D E M n)

theorem rule_left (h : n ∈ share 0) (D E M : Shade) : dialRule D E M n = D := if_pos h

theorem rule_right (h : n ∈ share 1) (D E M : Shade) : dialRule D E M n = E := by
  have l : n ∉ share 0 := fun b => Set.disjoint_left.mp (share_disjoint Nat.zero_ne_one) b h
  rw [dialRule,if_neg l,if_pos h]

theorem rule_extra (h : n ∈ share 2) (D E M : Shade) : dialRule D E M n = thirdRule D E M n := by
  have l : n ∉ share 0 := fun b => Set.disjoint_left.mp (share_disjoint (by decide : 0 ≠ 2)) b h
  have p : n ∉ share 1 := fun b => Set.disjoint_left.mp (share_disjoint (by decide : 1 ≠ 2)) b h
  rw [dialRule,if_neg l,if_neg p]

theorem inside_rule (g : D ∩ E ⊆ M) (n : ℕ) : D ∩ E ⊆ dialRule D E M n := by
  rw [dialRule]
  split
  · exact inter_subset_left _ _
  split
  · exact inter_subset_right _ _
  exact fun _ h => ⟨Or.inl h.1,sits_near _ _ (g h)⟩

theorem outside_rule (D E M : Shade) (n : ℕ) : dialRule D E M n ⊆ D ∪ E := by
  rw [dialRule]
  split
  · exact subset_union_left _ _
  split
  · exact subset_union_right _ _
  exact inter_subset_left _ _

theorem rule_clopen (a : IsClopen D) (b : IsClopen E) (M : Shade) (n : ℕ) :
    IsClopen (dialRule D E M n) := by
  rw [dialRule]
  split
  · exact a
  split
  · exact b
  exact (a.union b).inter (near_clopen _ _)

theorem window_open (r : ℕ → ℕ) (a : IsClopen D) (b : IsClopen E) (M : Shade) :
    IsOpen (dialLamp r D E M) :=
  (screen_closed_open (a.inter b)).2.union (isOpen_iUnion fun n =>
    (layer_clopen r n).2.inter (screen_closed_open (rule_clopen a b M n)).2)

theorem window_bound (r : ℕ → ℕ) (D E M : Shade) :
    dialLamp r D E M ⊆ screened (D ∪ E) := by
  rintro y (h|h)
  · exact ⟨h.1,Or.inl h.2.1⟩
  obtain ⟨n,_,a,b⟩ := mem_iUnion.mp h
  exact ⟨a,outside_rule _ _ _ _ b⟩

end
end Lens

#print axioms Lens.near_clopen
#print axioms Lens.sits_near
#print axioms Lens.near_digits
#print axioms Lens.wide_clock
#print axioms Lens.rule_left
#print axioms Lens.rule_right
#print axioms Lens.rule_extra
#print axioms Lens.inside_rule
#print axioms Lens.outside_rule
#print axioms Lens.rule_clopen
#print axioms Lens.window_open
#print axioms Lens.window_bound
