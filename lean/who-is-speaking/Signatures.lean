import ReadTable

/- One bit per usable mark and a flag for G. All bits are logical
   propositions. No choice of a representative of each type is used. -/
namespace Cell
open Plan TheoremIV Preimage

structure Sign (m : Nat) where
  marks : Fin m → Prop
  wins : Prop

variable {X : Type} {m : Nat} {A : SubsetOf X} {U : Family X}
  {V : Nat → SubsetOf X}

theorem sameSign {t s : Sign m} (h : ∀ i, t.marks i ↔ s.marks i)
    (e : t.wins ↔ s.wins) : t = s := by
  cases t
  cases s
  exact congr (congrArg Sign.mk (funext (fun i => propext (h i)))) (propext e)

def light (n : Nat) (s : Sign m) : Prop := ∃ i, i.val = n ∧ s.marks i
def code (m : Nat) (U : Family X) (V : Nat → SubsetOf X) (x : X) : Sign m :=
  ⟨fun i => V i.val x, U (fun y => y = x)⟩
def picked (m : Nat) (U : Family X) (V : Nat → SubsetOf X) : Sign m :=
  ⟨fun i => U (V i.val), U (fun x => U (fun y => y = x))⟩
def chart (m : Nat) (A : SubsetOf X) (U : Family X) (V : Nat → SubsetOf X) :
    Table (Sign m) where
  tick := light
  winner := Sign.wins
  present := fun s => ∃ x, A x ∧ code m U V x = s
  more := repeated A (code m U V)
  chosen := picked m U V

theorem outcome (em : EM) (u : Ultra U) (p : SubsetOf X) :
    U (fun x => p x ↔ U p) := by
  rcases em (U p) with h | h
  · exact u.up h (fun _ t => ⟨fun _ => h,fun _ => t⟩)
  · exact u.up ((u.neg _).mpr h)
      (fun _ t => ⟨fun a => (t a).elim,fun b => (h b).elim⟩)

theorem picksCode (em : EM) (u : Ultra U) (m : Nat) (V : Nat → SubsetOf X) :
    U (fun x => code m U V x = picked m U V) := by
  have t := u.initial (fun i x => V i x ↔ U (V i)) (fun i => outcome em u (V i)) m
  have w := outcome em u (fun x => U (fun y => y = x))
  exact u.up (u.meet t w) (fun _ a => sameSign (fun i => a.1 i.val i.isLt) a.2)

theorem coversChart (em : EM) (u : Ultra U) (a : U A) (m : Nat)
    (V : Nat → SubsetOf X) : Covers m A U V (code m U V) (chart m A U V) := by
  refine ⟨?_,fun _ _ => Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,
    u.meet a (picksCode em u m V)⟩
  intro n b x _
  constructor
  · intro v
    exact ⟨⟨n,b⟩,rfl,v⟩
  · rintro ⟨i,k,v⟩
    exact k ▸ (show V i.val x from v)

theorem occupied (em : EM) (u : Ultra U) (a : U A) (m : Nat)
    (V : Nat → SubsetOf X) :
    (chart m A U V).present (picked m U V) :=
  u.some em (u.meet a (picksCode em u m V))

theorem codeTruth {I : Type} {B : I → SubsetOf X} {P : Rule X I}
    (em : EM) (h : Full B P) (Z : Nat → Property X I)
    (q : Phrase) (b : uses m q) (i : I) (x : X) (a : B i x) :
    interpret (here B P) Z q x i ↔
    eval (chart m (B i) (record P i) (fun n y => Z n y i)) q
         (code m (record P i) (fun n y => Z n y i) x) := by
  have l := acceptsHere h.2.1 i
  exact allRules em h (V:=Z) (coversChart em l.1 l.2 m _) q b x a

end Cell

#print axioms Cell.Sign
#print axioms Cell.sameSign
#print axioms Cell.light
#print axioms Cell.code
#print axioms Cell.picked
#print axioms Cell.chart
#print axioms Cell.outcome
#print axioms Cell.picksCode
#print axioms Cell.coversChart
#print axioms Cell.occupied
#print axioms Cell.codeTruth
