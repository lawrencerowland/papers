import StartTwice

/- For depth two, keep the whole support. A depth-one subexpression
   may now be read at the bearer or a chosen existential witness.
   One extra copy at the start and one per witness type suffice. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {L : List (Sign m)}

theorem innerMatch (em : EM) (l : Legal r) (j : Legal u) (c : r.chosen = u.chosen)
    (f : ∀ t, r.present t ↔ u.present t) (b : r.present t) (w : r.more t → u.more t)
    (a : withinDepth m 1 q) (o : active r q) : eval r q t ↔ eval u q t := by
  rcases em (u.more t) with e | e
  · obtain ⟨_,_,v⟩ := collect em r q
    exact startMatch l j c (fun i => (f i).mpr) (fun i _ => (f i).mp) e b a v (.inr o)
  · exact nearMatch l j ⟨rfl,c,f,⟨w,fun z => (e z).elim⟩⟩ q a

theorem outerMatch (em : EM) (l : Legal r) (j : Legal u) (g : r.chosen.wins)
    (c : r.chosen = u.chosen) (f : ∀ t, r.present t ↔ u.present t)
    (w : ∀ t, t ∈ L → r.more t → u.more t) (b : r.present s) (e : u.more s)
    (a : withinDepth m 2 q) (o : active r q) (p : backed r L q) :
    eval r q s ↔ eval u q s := by
  induction q with
  | yes | atom _ | necessary | bearer => exact flatMatch l j s _ ⟨a.1,Nat.le_refl 0⟩
  | oppositeOf _ ih => exact not_congr (ih a o p)
  | both _ _ dh eh =>
    have t := Nat.max_le.mp a.2
    exact and_congr (dh ⟨a.1.1,t.1⟩ o.1 p.1) (eh ⟨a.1.2,t.2⟩ o.2 p.2)
  | can d _ => exact innerMatch (q:=d) em l j c f b (fun _ => e) ⟨a.1,Nat.le_of_succ_le_succ a.2⟩ o
  | positive d _ =>
    change eval r d r.chosen ↔ eval u d u.chosen
    rw [← c]
    exact innerMatch (q:=d) em l j c f l.chosen (fun t => ((l.only _ l.chosen g).2 t).elim)
      ⟨a.1,Nat.le_of_succ_le_succ a.2⟩ o
  | existsNow d _ =>
    obtain ⟨t,h,x,v⟩ := p.1 o.1
    exact ⟨fun _ => ⟨t,(f t).mp x,(innerMatch (q:=d) em l j c f x (w t h)
      ⟨a.1,Nat.le_of_succ_le_succ a.2⟩ o.2).mp v⟩,fun _ => o.1⟩
  | essence d _ => exact ⟨fun x => (o.1 s b x).elim, fun x => (x.2.1 e).elim⟩

theorem repeatWitnesses (em : EM) (l : Legal r) (g : r.chosen.wins) (b : r.present s)
    (a : withinDepth m 2 q) (v : eval r q s) (n : s ≠ r.chosen) (o : active r q) :
    short (2^m + 1 + (exCost q + 1)) q := by
  obtain ⟨L,t,j⟩ := collect em r q
  let u := room r (fun _ => True) (fun i => i=s ∨ (i ∈ L ∧ r.more i))
  have k : Legal u := roomOK l g True.intro
  have f : ∀ i, r.present i ↔ u.present i := fun _ => ⟨fun w => ⟨w,True.intro⟩,And.left⟩
  have w : ∀ i, i ∈ L → r.more i → u.more i := by
    intro i p z
    refine ⟨(f _).mp (l.two i z),?_,Or.inr ⟨p,z⟩⟩
    intro h
    exact (l.only _ l.chosen g).2 (h ▸ z)
  have y := (f _).mp b
  have d := (outerMatch em l k g rfl f w b ⟨y,n,Or.inl rfl⟩ a o j).mp v
  apply relax (oncePlus em k g y a.1 d (s::L) ?_)
  · exact Nat.add_le_add_left (Nat.succ_le_succ t) _
  · exact fun i z => List.mem_cons.mpr (z.2.2.imp id And.left)

end Cell

#print axioms Cell.innerMatch
#print axioms Cell.outerMatch
#print axioms Cell.repeatWitnesses
