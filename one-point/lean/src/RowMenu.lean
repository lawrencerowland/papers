import DressedRow
/-! Countable menu of instructions with finitely many choices at each precision. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {g h : Hue} {y z : RowLabel} {F G : RowLabel → RowLabel}
variable {s v w : Dressed} {A B : Dressed → Dressed} {d : ℕ}

abbrev MoveData (n : ℕ) := Bool × Chips n × Chips n
abbrev MendData (n : ℕ) := Chips n × (Fin n → Chips n)
abbrev RowOrder := ℕ ⊕ ((Σ n, MoveData n) ⊕ (Σ n, MendData n))

def execute : RowOrder → RowLabel → RowLabel
  | .inl i => strike i
  | .inr (.inl ⟨_,a,b,c⟩) => slide a (pad b) (pad c)
  | .inr (.inr ⟨n,b,v⟩) => repair n b v

theorem execute_ok (q : RowOrder) : Motion (execute q) ∧ sends (execute q) := by
  rcases q with i|(⟨_,a,b,c⟩|⟨_,b,v⟩)
  · exact ⟨strike_ok i,Or.inr ⟨_,strike_pin i⟩⟩
  · exact ⟨slide_ok _ _ _,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨repair_ok _ _,Or.inl ⟨rfl,rfl⟩⟩

abbrev FullOrder := ℕ × RowOrder

def playRow (q : FullOrder) (v : Dressed) :=
  printBadge (q.1+1) (execute q.2 v.1)

theorem play_cont (q : FullOrder) : Continuous (playRow q) :=
  (printBadge_cont _).comp ((execute_ok _).1.cont.comp continuous_fst)

theorem menu_exists : ∃ f : ℕ → FullOrder, Surjective f := by
  haveI : Nonempty FullOrder := ⟨0,.inl 0⟩
  exact exists_surjective_nat FullOrder

def instr (k : ℕ) := playRow (choose menu_exists k.unpair.1)

theorem do_later (q : FullOrder) (m : ℕ) : ∃ k ≥ m, instr k = playRow q := by
  obtain ⟨i,u⟩ := choose_spec menu_exists q
  exact ⟨Nat.pair i m,Nat.right_le_pair _ _,by simp [instr,u]⟩

def slideBy {n : ℕ} (d : MoveData n) : RowOrder := .inr (.inl ⟨n,d⟩)
def mendBy {n : ℕ} (d : MendData n) : RowOrder := .inr (.inr ⟨n,d⟩)

theorem can_slide (n : ℕ) (y z : RowLabel) :
    ∃ d : MoveData n, glance n (execute (slideBy d) y) = glance n z := by
  refine ⟨(z.1,take n z.2.1 - take n y.2.1,take n z.2.2 - take n y.2.2),?_⟩
  simp only [slideBy,execute,glance,slide,map_add,take_pad,add_sub_cancel]

theorem can_mend (f : Motion F) (u : sends F ∨ F = id) (n : ℕ) :
    ∃ d : MendData n, ∀ y ∈ insert seedLabel panelRow,
      ∃ z ∈ panelRow, glance n (execute (mendBy d) (F y)) = glance n z :=
  ⟨(fixColour n F,chosenPins n F),fun _ h => amend_all f u n h⟩
theorem dress_slide (n : ℕ) (y : RowLabel) (v : Dressed) :
    ∃ b : MoveData (reach (n+1)),
      glimpse n (printBadge (n+1) (execute (slideBy b) y)) = glimpse n v := by
  obtain ⟨i,_,l,e⟩ := all_badges v.1.2.1 v.2 (Nat.succ_pos n)
  let z : RowLabel := (v.1.1,v.1.2.1 + dot i,v.1.2.2)
  obtain ⟨b,h⟩ := can_slide (reach (n+1)) y z
  have a : glance n z = glance n v.1 := by
    have w : take n (dot i) = take n 0 := (sees _).mpr fun j u => by
      simp [dot,show j ≠ i by omega]
    simp [z,glance,w]
  have t : badge (n+1) (execute (slideBy b) y).2.1 = badge (n+1) z.2.1 :=
    congrArg face (badgeCode_reads (inspect_colour h))
  exact ⟨b,Prod.ext ((glance_lower (show n ≤ reach (n+1) by unfold reach;omega) h).trans a)
    ((congrArg (fun a : Badge => take n a.val) t).trans (lower (Nat.le_succ _) e))⟩

theorem dress_mend (f : Motion F) (u : sends F ∨ F = id) (n : ℕ) :
    ∃ b : MendData (reach (n+1)), ∀ v ∈ insert (bare seedLabel) dressedRow,
      ∃ w ∈ dressedRow,
        glimpse n (printBadge (n+1) (execute (mendBy b) (F v.1))) = glimpse n w := by
  obtain ⟨b,h⟩ := can_mend f u (reach (n+1))
  refine ⟨b,fun v a => ?_⟩
  have p : v.1 ∈ insert seedLabel panelRow := by
    rcases a with e|l
    · rw [show v = bare seedLabel from e]
      exact mem_insert _ _
    · exact mem_insert_of_mem _ l.1
  obtain ⟨z,s,t⟩ := h _ p
  exact glimpse_landing s t

end
end Lens

#print axioms Lens.execute_ok
#print axioms Lens.play_cont
#print axioms Lens.menu_exists
#print axioms Lens.do_later
#print axioms Lens.can_slide
#print axioms Lens.can_mend
#print axioms Lens.dress_slide
#print axioms Lens.dress_mend
