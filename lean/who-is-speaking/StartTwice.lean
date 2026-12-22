import Room

/- At depth one every question about essence is asked at the starting
   person. If those answers are all no, a fresh copy can keep them so. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {L : List (Sign m)}

theorem startMatch (l : Legal r) (j : Legal u)
    (c : r.chosen = u.chosen) (z : ∀ t, u.present t → r.present t)
    (f : ∀ t, t ∈ L → r.present t → u.present t) (w : u.more s)
    (b : r.present s) (a : withinDepth m 1 q) (v : backed r L q)
    (o : r.more s ∨ active r q) : eval r q s ↔ eval u q s := by
  induction q with
  | yes | atom _ | necessary | bearer => exact flatMatch l j s _ ⟨a.1,Nat.le_refl 0⟩
  | oppositeOf _ ih => exact not_congr (ih a v o)
  | both _ _ dh eh =>
    have t := Nat.max_le.mp a.2
    exact and_congr (dh ⟨a.1.1,t.1⟩ v.1 (o.imp id And.left))
      (eh ⟨a.1.2,t.2⟩ v.2 (o.imp id And.right))
  | can d _ => exact flatMatch l j s d ⟨a.1,Nat.le_of_succ_le_succ a.2⟩
  | positive d _ =>
    change eval r d r.chosen ↔ eval u d u.chosen
    rw [c]
    exact flatMatch l j _ d ⟨a.1,Nat.le_of_succ_le_succ a.2⟩
  | existsNow d _ =>
    have h := fun t => flatMatch l j t d ⟨a.1,Nat.le_of_succ_le_succ a.2⟩
    constructor
    · intro x
      obtain ⟨t,p,e,y⟩ := v.1 x
      exact ⟨t,f t p e,(h t).mp y⟩
    · rintro ⟨t,p,e⟩
      exact ⟨t,z t p,(h t).mpr e⟩
  | essence d _ =>
    exact ⟨fun e => (o.elim e.2.1 (fun p => p.1 s b e)).elim, fun e => (e.2.1 w).elim⟩

theorem smallerSize {a b : Nat} (p : short a q) (d : short b q) :
    short (min a b) q := by
  rcases Nat.le_total a b with h|h
  · rw [Nat.min_eq_left h]; exact p
  · rw [Nat.min_eq_right h]; exact d

theorem repeatStart (em : EM) (l : Legal r) (g : r.chosen.wins)
    (b : r.present s) (a : withinDepth m 1 q) (v : eval r q s)
    (n : s ≠ r.chosen) (o : r.more s ∨ active r q) (y : exCost q ≤ e) :
    short (min (e+3) (2^m+2)) q := by
  obtain ⟨L,t,j⟩ := collect em r q
  let A := fun u => u = r.chosen ∨ u = s ∨ u ∈ L
  let u := room r A (fun t => t = s)
  have k : Legal u := roomOK l g (Or.inl rfl)
  have p : u.present s := ⟨b,Or.inr (Or.inl rfl)⟩
  have w : u.more s := ⟨p,n,rfl⟩
  have d : eval u q s := (startMatch l k rfl (fun _ => And.left)
    (fun _ z h => ⟨h,Or.inr (Or.inr z)⟩) w b a j o).mp v
  apply smallerSize
  · let left := leftSeat (m:=m) Empty
    have h : ∀ i, u.present i → left i ∈ left r.chosen::left s::L.map left := by
      intro i z
      rcases z.2 with f|f|f
      · exact List.mem_cons.mpr (.inl (congrArg _ f))
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (congrArg _ f)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨i,f,rfl⟩))
    have x := seatBound em k g p a.1 d _ [spare s] h
      (fun _ z => List.mem_cons.mpr (.inl (congrArg spare z.2.2)))
    rw [List.length_cons,List.length_cons,List.length_map] at x
    exact relax x (Nat.add_le_add_right (Nat.le_trans t y) 3)
  · exact oncePlus em k g p a.1 d [s] (fun _ z => List.mem_cons.mpr (.inl z.2.2))

end Cell

#print axioms Cell.startMatch
#print axioms Cell.smallerSize
#print axioms Cell.repeatStart
