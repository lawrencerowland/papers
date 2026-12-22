import NoFavour

/- Classification of the possible votes on ADMITTED tests. A single
   finite actual roster is enough, even with infinitely many worlds. -/
namespace Bearer
open TheoremIV

variable {D W C : Type} {q : D → W → C} {E : Property D W}
  {P : Property D W → W → Prop} {w : W}

def Ballot (q : D → W → C) (P : Property D W → W → Prop) (c : C) :=
  ∀ p u, P (Test q p) u ↔ p c

theorem missingVote (e : Decides) (h : Six (OpenVote E P) (Admit q))
    (m : ¬ ∃ i, E i w ∧ Elected (OpenVote E P) (Admit q) i w)
    (l : List D) : ∃ X, Admit q X ∧ P X w ∧ ∀ i, i ∈ l → E i w → ¬ X i w := by
  induction l with
  | nil =>
    exact ⟨_,h.ax3.1,h.ax3.2 w,fun _ n => by cases n⟩
  | cons i l ih =>
    obtain ⟨X,b,p,u⟩ := ih
    rcases e (E i w) with a|a
    · have t : ∃ Y, Admit q Y ∧ P Y w ∧ ¬ Y i w := by
        apply e.dne
        intro n
        exact m ⟨i,a,fun Y f k => e.dne (fun z => n ⟨Y,f,k,z⟩)⟩
      obtain ⟨Y,f,k,r⟩ := t
      refine ⟨_,closedAnd q X Y b f,h.ax1 w X Y b f p k,?_⟩
      rintro j d j' ⟨v,o⟩
      cases d with
      | head => exact r o
      | tail _ t => exact u j t j' v
    · refine ⟨X,b,p,?_⟩
      intro j d j'
      cases d with
      | head => exact (a j').elim
      | tail _ t => exact u j t j'

theorem finiteRecipient (e : Decides) (h : Six (OpenVote E P) (Admit q))
    (l : List D) (f : ∀ i, E i w → i ∈ l) :
    ∃ i, E i w ∧ Elected (OpenVote E P) (Admit q) i w := by
  apply e.dne
  intro k
  obtain ⟨X,b,p,u⟩ := missingVote e h k l
  have a := h.ax1 w X _ b h.ax3.1 p (h.ax3.2 w)
  obtain ⟨v,_,y,_,m,n⟩ := realisation e h (closedNeg q) w _ (closedAnd q _ _ b h.ax3.1) a
  obtain ⟨i,j,r⟩ := (arbitraryVote q E P y v).mp n w
  exact u i (f i j) j ((b i w y v r).mpr m)

theorem personDecides (e : Decides) (h : Six (OpenVote E P) (Admit q))
    {i : D} (k : Elected (OpenVote E P) (Admit q) i w) :
    Ballot q P (q i w) ∧ Recurs q E (q i w) := by
  refine ⟨?_,(arbitraryVote q E P i w).mp (k _ h.ax3.1 (h.ax3.2 _))⟩
  intro p u
  have a := tests q p
  constructor
  · intro b
    exact k _ a (h.ax2b u _ a b w trivial)
  · intro t
    apply e.dne
    intro n
    have l := (h.ax2a u _ a).mp n
    exact k _ (closedNeg q _ a) (h.ax2b u _ (closedNeg q _ a) l w trivial) t

theorem ballotUnique (w : W) {c d : C} (a : Ballot q P c) (b : Ballot q P d) : c = d :=
  (a (fun z => z=d) w).mp ((b (fun z => z=d) w).mpr rfl)

theorem finiteBallot (e : Decides) (h : Six (OpenVote E P) (Admit q))
    (l : List D) (f : ∀ i, E i w → i ∈ l) :
    ∃ c, Recurs q E c ∧ Ballot q P c ∧ ∀ d, Ballot q P d → d = c := by
  obtain ⟨i,_,a⟩ := finiteRecipient e h l f
  obtain ⟨b,k⟩ := personDecides e h a
  exact ⟨q i w,k,b,fun _ d => ballotUnique w d b⟩

theorem converseBallot {c : C} (h : Recurs q E c) :
    Six (Cluster q E c) (Admit q) ∧ Ballot q (Cluster q E c).P c :=
  ⟨six _ _ _ h,vote _ _ _ h⟩

theorem determineAll {c : C} (p : Ballot q P c) (r : Recurs q E c)
    (X : Property D W) (a : Admit q X) (u : W) :
    P X u ↔ (Cluster q E c).P X u := by
  obtain ⟨f,rfl⟩ := (factors q).mp a
  exact (p f u).trans (vote q E c r f u).symm

end Bearer

#print axioms Bearer.Ballot
#print axioms Bearer.missingVote
#print axioms Bearer.finiteRecipient
#print axioms Bearer.personDecides
#print axioms Bearer.ballotUnique
#print axioms Bearer.finiteBallot
#print axioms Bearer.converseBallot
#print axioms Bearer.determineAll
