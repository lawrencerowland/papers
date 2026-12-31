import Timetables

/-!
A single list of compact spaces of starting points suffices, provided that
starting points which pass a specified test at a specified time form an
open set and each trace hits A arbitrarily late.
-/
namespace Blue
open Set
variable {A : Set ℕ} {F : Tests}

theorem compact_bound {X : Type*} [TopologicalSpace X] {K : Set X}
    (k : IsCompact K) (visit : X → Set ℕ)
    (o : ∀ i, IsOpen {x | i ∈ visit x})
    (u : ∀ x ∈ K, Unbounded (A ∩ visit x)) (n : ℕ) :
    ∃ m : ℕ, ∀ x ∈ K, ∃ i ∈ A ∩ visit x, n ≤ i ∧ i < m := by
  classical
  let U : ℕ → Set X := fun i => if i ∈ A ∧ n ≤ i then {x | i ∈ visit x} else ∅
  have p : ∀ i, IsOpen (U i) := by
    intro i
    dsimp only [U]
    split
    · exact o i
    · exact isOpen_empty
  have c : K ⊆ ⋃ i, U i := by
    intro x s
    obtain ⟨i,⟨a,t⟩,e⟩ := u x s n
    exact mem_iUnion.mpr ⟨i,by simpa only [U, if_pos (And.intro a e)] using t⟩
  obtain ⟨D,r⟩ := k.elim_finite_subcover _ p c
  refine ⟨D.sup id + 1,fun x s => ?_⟩
  obtain ⟨i,z⟩ := mem_iUnion.mp (r s)
  obtain ⟨d,v⟩ := mem_iUnion.mp z
  have l : i ≤ D.sup id := Finset.le_sup (f := id) d
  by_cases e : i ∈ A ∧ n ≤ i
  · rw [show U i = {x | i ∈ visit x} by simp [U,e]] at v
    exact ⟨i,⟨e.1,v⟩, e.2, Nat.lt_succ_of_le l⟩
  · simp [U,e] at v

theorem union_bound (G : ℕ → Tests)
    (p : ∀ r n : ℕ, ∃ m : ℕ, ∀ S ∈ G r, ∃ i ∈ A ∩ S, n ≤ i ∧ i < m)
    (e : ∀ S ∈ F, ∃ r, ∃ D ∈ G r, D ⊆ S) : Timetable A F := by
  classical
  choose d w using p
  apply iff_bound.mpr
  refine ⟨fun n => (Finset.range (n+1)).sup (fun r => d r n),fun S s => ?_⟩
  obtain ⟨r,D,t,b⟩ := e S s
  refine ⟨r,fun n l => ?_⟩
  obtain ⟨i,⟨a,v⟩,z,g⟩ := w r n D t
  exact ⟨i,⟨a,b v⟩,z,lt_of_lt_of_le g (Finset.le_sup (f:=fun r => d r n)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le l)))⟩

theorem compact_list {X : ℕ → Type*} [∀ r, TopologicalSpace (X r)]
    (K : ∀ r, Set (X r)) (k : ∀ r, IsCompact (K r)) (visit : ∀ r, X r → Set ℕ)
    (o : ∀ r i, IsOpen {x | i ∈ visit r x})
    (u : ∀ r, ∀ x ∈ K r, Unbounded (A ∩ visit r x))
    (e : ∀ S ∈ F, ∃ r, ∃ x ∈ K r, visit r x ⊆ S) : Timetable A F := by
  apply union_bound (fun r => (visit r) '' (K r))
  · intro r n
    obtain ⟨m,w⟩ := compact_bound (k r) (visit r) (o r) (u r) n
    refine ⟨m,?_⟩
    rintro _ ⟨x,s,rfl⟩
    exact w x s
  · intro S s
    obtain ⟨r,x,t,b⟩ := e S s
    exact ⟨r,_,mem_image_of_mem _ t,b⟩

/-- Here the origin is excluded. K can be the entire phase space,
or a compact set of points within the target. -/
def Visits {X : Type*} (T : X → X) (U : Set X) (x : X) : Set ℕ :=
  {i | 0 < i ∧ T^[i] x ∈ U}

theorem fixed_systems {X : ℕ → Type*} [∀ r, TopologicalSpace (X r)]
    (K U : ∀ r, Set (X r)) (T : ∀ r, X r → X r)
    (k : ∀ r, IsCompact (K r)) (o : ∀ r, IsOpen (U r)) (c : ∀ r, Continuous (T r))
    (u : ∀ r, ∀ x ∈ K r, Unbounded (A ∩ Visits (T r) (U r) x))
    (e : ∀ S ∈ F, ∃ r, ∃ x ∈ K r, Visits (T r) (U r) x ⊆ S) :
    Timetable A F := by
  apply compact_list K k (fun r => Visits (T r) (U r)) _ u e
  intro r i
  cases i with
  | zero => simp [Visits]
  | succ i =>
    simpa [Visits] using (o r).preimage ((c r).iterate (i+1))

end Blue

#print axioms Blue.compact_bound
#print axioms Blue.union_bound
#print axioms Blue.compact_list
#print axioms Blue.fixed_systems
