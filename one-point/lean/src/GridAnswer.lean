import FiniteGrid
/-! On words with bounded grid width, the right-ideal test and the return test agree, with explicit size bounds. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
attribute [local instance] Ultrafilter.addSemigroup
open Blue.Orbit
variable {w : Word} {n m d k b t i : ℕ} {p : Inside.Beta} {R : Set Inside.Beta}
variable {s : Finset (Orbit.Phase w)} {K U : Set (Orbit.Phase w)}

theorem grid_plan (a : gridWidth w d) (h : Inside.RightSide.hyper (positiveDates (days w))) :
    ∃ D : Finset (Phase w), (D : Set _) ⊆ onLamp w ∧ D.card ≤ d ∧
      (w 0 = false → D.card < d) ∧ irredundant Orbit.step (Orbit.start w) (D : Set _) := by
  rw [words_days,right_inspections (cont w) (words_clopen w)] at h
  obtain ⟨K,r,c,v⟩ := h
  obtain ⟨D,l,y,g,e⟩ := grid_inspection a c v
  refine ⟨D,l.trans r,y,fun b => g (fun s => ?_),e⟩
  exact Bool.false_ne_true (b.symm.trans (r s))

theorem grid_answer (a : gridWidth w d) :
    Inside.RightSide.hyper (positiveDates (days w)) ↔ days w ∈ central := by
  refine ⟨fun h => ?_, returns_hyper⟩
  obtain ⟨D,l,_,_,e⟩ := grid_plan a h
  rw [words_days,Chorus.target (cont w) (words_clopen w)]
  exact ⟨D,l,e.1⟩

theorem few_powers (o : IsOpen U) (h : allPowers w ⊆ U) :
    ∃ m > 0, powerFibre Orbit.step (Orbit.start w) m ⊆ U := by
  let F (m : ℕ+) := powerFibre Orbit.step (Orbit.start w) m.val ∩ Uᶜ
  have v (m : ℕ+) : IsClosed (F m) := (power_closed _ _ _).inter o.isClosed_compl
  have b : Directed (· ⊇ ·) F := by
    intro i j
    exact ⟨⟨i.val*j.val,Nat.mul_pos i.property j.property⟩,
      inter_subset_inter (power_down _ _ (dvd_mul_right _ _)) Subset.rfl,
      inter_subset_inter (power_down _ _ (dvd_mul_left _ _)) Subset.rfl⟩
  by_contra! z
  have u (i : ℕ+) : (F i).Nonempty := by
    obtain ⟨y,v,g⟩ := not_subset.mp (z i.val i.property)
    exact ⟨y,v,g⟩
  obtain ⟨y,t⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F b u
    (fun _ => (v _).isCompact) v
  exact (mem_iInter.mp t 1).2 (h (fun m l => (mem_iInter.mp t ⟨m,l⟩).1))

theorem powers_grid (f : (allPowers w).Finite) : ∃ d, gridWidth w d := by
  let s := f.toFinset
  let v := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s,fun n => ?_⟩
  let U : Set (Phase w) := ⋃ y ∈ allPowers w, Subtype.val ⁻¹' PiNat.cylinder y.val n
  have o : IsOpen U := isOpen_biUnion fun _ _ =>
    (PiNat.isOpen_cylinder _ _ _).preimage continuous_subtype_val
  have u : allPowers w ⊆ U := fun y h => mem_iUnion₂.mpr ⟨y,h,PiNat.self_mem_cylinder _ _⟩
  obtain ⟨m,h,p⟩ := few_powers o u
  refine ⟨m,h,fun i => (v i).val.val,fun k => ?_⟩
  have g : Orbit.step^[m*k] (Orbit.start w) ∈ U :=
    p (subset_closure ⟨m*k,dvd_mul_right _ _,rfl⟩)
  obtain ⟨y,l,r⟩ := mem_iUnion₂.mp g
  obtain ⟨i,e⟩ := v.surjective ⟨y,f.mem_toFinset.mpr l⟩
  refine ⟨i,fun j q => ?_⟩
  dsimp only
  rw [e]
  have a := r j q
  rw [evaluate] at a
  exact a

theorem widths_iff (w : Word) : (∃ d, gridWidth w d) ↔ (allPowers w).Finite :=
  ⟨fun ⟨_,h⟩ => grid_finite h,powers_grid⟩
end
end Lens

#print axioms Lens.grid_plan
#print axioms Lens.grid_answer
#print axioms Lens.few_powers
#print axioms Lens.powers_grid
#print axioms Lens.widths_iff
