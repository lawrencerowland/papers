import Active

/- Choose at most one witness type per existential occurrence.
   Only finite recursion is used. Duplicates in the list are harmless. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {L K : List (Sign m)}

def backed (r : Table (Sign m)) (L : List (Sign m)) : Phrase → Prop
  | .atom _ | .yes | .necessary | .bearer => True
  | .both d f => backed r L d ∧ backed r L f
  | .can d | .oppositeOf d | .positive d | .essence d => backed r L d
  | .existsNow d =>
      (eval r (.existsNow d) r.chosen → ∃ t, t ∈ L ∧ r.present t ∧ eval r d t) ∧ backed r L d

theorem backedMore (j : ∀ t, t ∈ L → t ∈ K) (h : backed r L q) : backed r K q := by
  induction q with
  | yes | necessary | atom _ | bearer => exact True.intro
  | oppositeOf _ ih | positive _ ih | can _ ih | essence _ ih => exact ih h
  | both _ _ f g => exact ⟨f h.1,g h.2⟩
  | existsNow d ih =>
    refine ⟨?_,ih h.2⟩
    intro p
    obtain ⟨t,w,b⟩ := h.1 p
    exact ⟨t,j _ w,b⟩

theorem collect (em : EM) (r : Table (Sign m)) (q : Phrase) :
    ∃ L, L.length ≤ exCost q ∧ backed r L q := by
  induction q with
  | yes | necessary | atom _ | bearer => exact ⟨[],Nat.le_refl 0,True.intro⟩
  | oppositeOf _ ih | positive _ ih | can _ ih | essence _ ih => exact ih
  | both _ _ f g =>
    obtain ⟨A,a,p⟩ := f
    obtain ⟨B,b,u⟩ := g
    refine ⟨A++B,?_,backedMore (fun _ j => (partOf _ _).mpr (.inl j)) p,
      backedMore (fun _ j => (partOf _ _).mpr (.inr j)) u⟩
    rw [List.length_append]
    exact Nat.add_le_add a b
  | existsNow d ih =>
    obtain ⟨A,a,p⟩ := ih
    rcases em (eval r (.existsNow d) r.chosen) with y | y
    · obtain ⟨t,b,w⟩ := y
      exact ⟨t::A,Nat.succ_le_succ a,fun _ => ⟨t,List.Mem.head _,b,w⟩,
        backedMore (fun _ j => List.mem_cons_of_mem _ j) p⟩
    · exact ⟨A,Nat.le_succ_of_le a,fun h => (y h).elim,p⟩

end Cell

#print axioms Cell.backed
#print axioms Cell.backedMore
#print axioms Cell.collect
