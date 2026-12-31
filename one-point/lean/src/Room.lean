import JointTests

/-! A countable family of requirements on the bundle indices.
Each can draw on an uncountable almost disjoint family. -/
namespace Joint
open Set Classical
noncomputable section

abbrev Demand := Dates → Prop

structure Sturdy (P : Demand) : Prop where
  up : ∀ {A B}, P A → A ⊆ B → P B
  either : ∀ {A B}, P (A ∪ B) → P A ∨ P B
  long : ∀ {A}, P A → Thin A → False

def Independent (F : Bits → Dates) := ∀ x y, x ≠ y → Thin (F x ∩ F y)

def Room (P : Demand) (A : Dates) :=
  ∃ F, Independent F ∧ ¬{x | P (A ∩ F x)}.Countable

variable {A B D : Dates} {P : Demand}

theorem Room.up (s : Sturdy P) (p : Room P A) (e : A ⊆ B) : Room P B := by
  obtain ⟨F,g,z⟩ := p
  exact ⟨F,g,fun h => z (h.mono fun y x => s.up (A:=A ∩ F y) (B:=B ∩ F y) x fun _ t => ⟨e t.1,t.2⟩)⟩

theorem Room.either (s : Sturdy P) (p : Room P (A ∪ B)) : Room P A ∨ Room P B := by
  obtain ⟨F,g,z⟩ := p
  by_cases a : {x | P (A ∩ F x)}.Countable
  · refine Or.inr ⟨F,g,fun b => z ((a.union b).mono ?_)⟩
    intro x u
    change P ((A ∪ B) ∩ F x) at u
    rw [union_inter_distrib_right] at u
    exact s.either u
  · exact Or.inl ⟨F,g,a⟩

theorem Room.long (s : Sturdy P) (p : Room P A) (q : Thin A) : False := by
  obtain ⟨F,_,z⟩ := p
  apply z
  exact (countable_empty (α:=Bits)).mono fun _ t => (s.long t (q.sub (inter_subset_left _ _))).elim

theorem retain (s : Sturdy P) (p : Room P A) {F : Bits → Dates} (e : Independent F) :
    {x | ¬Room P (A \ F x)}.Subsingleton := by
  intro x b y c
  by_contra h
  have q : Room P ((A \ F x) ∪ (A ∩ F x)) := Room.up s p
    (fun i a => if k : i ∈ F x then Or.inr ⟨a,k⟩ else Or.inl ⟨a,k⟩)
  have w := (Room.either s q).resolve_left b
  have z : Room P ((A \ F y) ∪ (F x ∩ F y)) := Room.up s w
    (fun i a => if k : i ∈ F y then Or.inr ⟨a.2,k⟩ else Or.inl ⟨a.1,k⟩)
  exact Room.long s ((Room.either s z).resolve_left c) (e x y h)

def Keep (Q : ℕ → Demand) (A : Dates) := ∀ i, Room (Q i) univ → Room (Q i) A

/-- Give away a piece for one demand. Keep all the demands available. -/
theorem give {Q : ℕ → Demand} (s : ∀ i, Sturdy (Q i)) (p : Keep Q A) (i : ℕ) :
    ∃ B ⊆ A, (Room (Q i) univ → Q i B) ∧ Keep Q (A \ B) := by
  by_cases t : Room (Q i) univ
  · obtain ⟨F,e,w⟩ := p i t
    let U := fun j => {x | Room (Q j) univ ∧ ¬Room (Q j) (A \ F x)}
    have k (j : ℕ) : (U j).Countable := by
      apply Subsingleton.countable
      intro x a y b
      exact retain (s j) (p j a.1) e a.2 b.2
    have l : ¬ {x | Q i (A ∩ F x)} ⊆ ⋃ j, U j :=
      fun v => w ((countable_iUnion k).mono v)
    obtain ⟨x,b,h⟩ := not_subset.mp l
    refine ⟨A ∩ F x,inter_subset_left _ _,fun _ => b,fun j c => ?_⟩
    have m : Room (Q j) (A \ F x) := by_contra fun r => h (mem_iUnion.mpr ⟨j,c,r⟩)
    exact Room.up (s j) m (fun _ q => ⟨q.1,fun a => q.2 a.2⟩)
  · exact ⟨∅,empty_subset _,fun d => (t d).elim,by simpa using p⟩

end
end Joint

#print axioms Joint.Room.up
#print axioms Joint.Room.either
#print axioms Joint.Room.long
#print axioms Joint.retain
#print axioms Joint.give
