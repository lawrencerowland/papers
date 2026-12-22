import Language

/- A table need not store the cardinalities of large classes.
   In addition to presence, it records just whether each occupied
   type is repeated. Positivity is read at a selected type. -/
namespace Cell
open Plan TheoremIV Preimage

def uses (m : Nat) : Phrase → Prop
  | .atom n => n < m
  | .oppositeOf u | .can u | .existsNow u | .positive u | .essence u => uses m u
  | .both u v => uses m u ∧ uses m v
  | .yes | .bearer | .necessary => True

structure Table (T : Type) where
  tick : Nat → T → Prop
  winner : T → Prop
  present : T → Prop
  more : T → Prop
  chosen : T

variable {X T I : Type}
def eval (r : Table T) : Phrase → T → Prop
  | .atom n => r.tick n
  | .yes => fun _ => True
  | .oppositeOf u => fun t => ¬eval r u t
  | .both u v => fun t => eval r u t ∧ eval r v t
  | .can u => eval r u
  | .existsNow u => fun _ => ∃ s, r.present s ∧ eval r u s
  | .positive u => fun _ => eval r u r.chosen
  | .essence u => fun t => eval r u t ∧ ¬r.more t ∧
        ∀ s, r.present s → eval r u s → s = t
  | .bearer => r.winner
  | .necessary => fun _ => True

def repeated (A : SubsetOf X) (label : X → T) (t : T) :=
  ∃ x y, A x ∧ A y ∧ label x = t ∧ label y = t ∧ x ≠ y

structure Covers (m : Nat) (A : SubsetOf X) (U : Family X) (V : Nat → SubsetOf X)
    (label : X → T) (r : Table T) : Prop where
  tick : ∀ n, n < m → ∀ x, A x → (V n x ↔ r.tick n (label x))
  flag : ∀ x, A x → (U (fun y => y = x) ↔ r.winner (label x))
  seen : ∀ t, r.present t ↔ ∃ x, A x ∧ label x = t
  many : ∀ t, r.more t ↔ repeated A label t
  chooses : U (fun x => A x ∧ label x = r.chosen)

variable {m : Nat} {A : SubsetOf X} {U : Family X} {V : Nat → SubsetOf X}
  {label : X → T} {r : Table T} {p : SubsetOf X} {q : SubsetOf T}

theorem positiveStep (em : EM) (u : Ultra U) (c : Covers m A U V label r)
    (h : ∀ x, A x → (p x ↔ q (label x))) : U p ↔ q r.chosen := by
  constructor
  · intro a
    obtain ⟨x,⟨e,b⟩,z⟩ := u.some em (u.meet c.chooses a)
    exact b ▸ (h x e).mp z
  · intro a
    exact u.up c.chooses (fun x t => (h x t.1).mpr (t.2.symm ▸ a))

theorem someoneStep (c : Covers m A U V label r)
    (h : ∀ x, A x → (p x ↔ q (label x))) :
    (∃ x, A x ∧ p x) ↔ ∃ t, r.present t ∧ q t := by
  constructor
  · rintro ⟨x,e,a⟩
    exact ⟨_,(c.seen _).mpr ⟨x,e,rfl⟩,(h x e).mp a⟩
  · rintro ⟨t,e,a⟩
    obtain ⟨x,b,rfl⟩ := (c.seen t).mp e
    exact ⟨x,b,(h x b).mpr a⟩

theorem essenceStep (em : EM) (c : Covers m A U V label r)
    (h : ∀ x, A x → (p x ↔ q (label x))) (x : X) (a : A x) :
    (p x ∧ ∀ y, A y → p y → y = x) ↔
      (q (label x) ∧ ¬r.more (label x) ∧ ∀ t, r.present t → q t → t = label x) := by
  constructor
  · rintro ⟨b,all⟩
    have f := (h x a).mp b
    refine ⟨f,?_,?_⟩
    · intro m2
      obtain ⟨y,z,u,v,s,t,n⟩ := (c.many _).mp m2
      exact n ((all y u ((h y u).mpr (s.symm ▸ f))).trans
        (all z v ((h z v).mpr (t.symm ▸ f))).symm)
    · intro t e g
      obtain ⟨y,u,rfl⟩ := (c.seen t).mp e
      exact congrArg label (all y u ((h y u).mpr g))
  · rintro ⟨b,one,all⟩
    refine ⟨(h x a).mpr b,?_⟩
    intro y u v
    have same := all _ ((c.seen _).mpr ⟨y,u,rfl⟩) ((h y u).mp v)
    exact em.dne (fun n => one ((c.many _).mpr ⟨y,x,u,a,same,rfl,n⟩))

theorem hereEss {A : I → SubsetOf X} {P : Rule X I} {Z : Property X I}
    {x : X} {i : I} :
    Ess (here A P) Z x i ↔ Z x i ∧ ∀ y, A i y → Z y i → y = x := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,fun y => b (fun z _ => z = x) rfl i rfl y⟩
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro Y v j e y u z
    change i=j at e
    subst j
    exact (b y u z).symm ▸ v

end Cell

#print axioms Cell.uses
#print axioms Cell.Table
#print axioms Cell.eval
#print axioms Cell.repeated
#print axioms Cell.Covers
#print axioms Cell.positiveStep
#print axioms Cell.someoneStep
#print axioms Cell.essenceStep
#print axioms Cell.hereEss
