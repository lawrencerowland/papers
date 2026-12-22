import Once

namespace Cell
open Plan Preimage
variable {m : Nat} {r u : Table (Sign m)} {s t : Sign m} {d : Phrase}

def line (d : Phrase) : List Phrase := [d,.positive d,.existsNow d,again d]

theorem lineDepth (h : withinDepth m 0 d) (p : Phrase) (a : p ∈ line d) :
    withinDepth m 2 p := by
  have b := Nat.succ_le_succ h.2
  have c := Nat.le_succ_of_le h.2
  change p ∈ d::(.positive d)::(.existsNow d)::(again d)::[] at a
  rcases List.mem_cons.mp a with rfl|a
  · exact ⟨h.1,Nat.le_succ_of_le c⟩
  rcases List.mem_cons.mp a with rfl|a
  · exact ⟨h.1,Nat.le_succ_of_le b⟩
  rcases List.mem_cons.mp a with rfl|a
  · exact ⟨h.1,Nat.le_succ_of_le b⟩
  rcases List.mem_cons.mp a with rfl|a
  · exact ⟨⟨h.1,h.1⟩,Nat.succ_le_succ (Nat.max_le.mpr ⟨c,b⟩)⟩
  · cases a

def prepare (l : List (Sign m)) (p : List Phrase) :=
  (∀ q, q ∈ p → withinDepth m 2 q) ∧
    ∀ t, t ∈ l → ∃ d, names t d ∧ ∀ q, q ∈ line d → q ∈ p

theorem getTests (em : EM) (l : List (Sign m)) : ∃ p, prepare l p := by
  induction l with
  | nil =>
    refine ⟨[],?_,?_⟩
    · intro d e
      cases e
    · intro s e
      cases e
  | cons s v ih =>
    obtain ⟨p,h,a⟩ := ih
    obtain ⟨d,g,b⟩ := flatName em s
    refine ⟨line d ++ p,?_,?_⟩
    · intro q e
      exact (partOf _ _).mp e |>.elim (lineDepth ⟨g.1,b⟩ q) (h q)
    · intro t w
      rcases List.mem_cons.mp w with rfl|y
      · exact ⟨d,g,fun q z => (partOf _ _).mpr (.inl z)⟩
      · obtain ⟨d',n,f⟩ := a _ y
        exact ⟨d',n,fun q z => (partOf _ _).mpr (.inr (f q z))⟩

def alike (p : List Phrase) (r u : Table (Sign m)) (s t : Sign m) :=
  ∀ q, q ∈ p → (eval r q s ↔ eval u q t)

theorem pinDown (em : EM) (a : Legal r) (b : Legal u) {p : List Phrase}
    (h : prepare (alphabet m) p) (e : alike p r u s t) : r = u ∧ s = t := by
  obtain ⟨d,x,y⟩ := h.2 t (allSigns em _)
  have j : s = t := (x.2 r a _).mp ((e _ (y d (List.Mem.head _))).mpr
    ((x.2 u b _).mpr rfl))
  obtain ⟨q,z,v⟩ := h.2 u.chosen (allSigns em _)
  have f : r.chosen = u.chosen := (z.2 r a _).mp ((e _ (v (.positive q)
    (List.Mem.tail _ (List.Mem.head _)))).mpr ((z.2 u b u.chosen).mpr rfl))
  have agreeCounts : ∀ i, (r.present i ↔ u.present i) ∧ (r.more i ↔ u.more i) := by
    intro i
    obtain ⟨w,g,k⟩ := h.2 i (allSigns em i)
    have l := e _ (k (.existsNow w) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have o := e _ (k (again w) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    exact ⟨(askOne a g s).symm.trans (l.trans (askOne b g t)),
      (askTwo em a g s).symm.trans (o.trans (askTwo em b g t))⟩
  have l : r.present = u.present := funext (fun i => propext (agreeCounts i).1)
  have g : r.more = u.more := funext (fun i => propext (agreeCounts i).2)
  have o := a.lightOK.trans b.lightOK.symm
  have w := a.winOK.trans b.winOK.symm
  refine ⟨?_,j⟩
  cases r
  cases u
  cases o
  cases w
  cases l
  cases g
  cases f
  rfl

theorem secondIff (em : EM) (l : Legal r) (k : Legal u) :
    atMost 2 r u s t ↔ r = u ∧ s = t := by
  constructor
  · intro z
    obtain ⟨p,h⟩ := getTests em (alphabet m)
    exact pinDown em l k h fun q v => z _ (h.1 q v)
  · rintro ⟨rfl,rfl⟩
    exact fun _ _ => Iff.rfl

end Cell

#print axioms Cell.line
#print axioms Cell.lineDepth
#print axioms Cell.prepare
#print axioms Cell.getTests
#print axioms Cell.alike
#print axioms Cell.pinDown
#print axioms Cell.secondIff
