import Assembly

/- A specified instrument gives a concrete prior account of a type.
   Its isolated buttons and read-out do not mention accessibility, necessity,
   identity, or a distinguished colour. The response is to all finite runs,
   including the empty run, from the state under examination. -/
namespace Bearer
open TheoremIV

structure Device (H A O : Type) where
  see : H → O
  step : H → A → H

variable {H A O : Type} (d : Device H A O)
def Run : H → List A → H
  | s, [] => s
  | s, a :: u => Run (d.step s a) u

def Response (s : H) (u : List A) := d.see (Run d s u)
def Unseen (s t : H) := Response d s = Response d t
def Respects (K : H → H → Prop) :=
  ∀ s t, K s t → d.see s = d.see t ∧ ∀ a, K (d.step s a) (d.step t a)

theorem respectsResponse : Respects d (Unseen d) := by
  intro s t e
  exact ⟨congrFun e [],fun a => funext (fun u => congrFun e (a :: u))⟩

theorem coarsest {K : H → H → Prop} (r : Respects d K) {s t : H} (e : K s t) :
    Unseen d s t := by
  funext u
  induction u generalizing s t with
  | nil => exact (r s t e).1
  | cons a _ ih => exact ih ((r s t e).2 a)

theorem concatenate (u v : List A) (s : H) :
    Run d s (u ++ v) = Run d (Run d s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a _ ih => exact ih (d.step s a)

def After (r : List A → O) (u v : List A) := r (u ++ v)
def Replies (r b : List A → O) := ∃ u, After r u = b

theorem follow (s : H) (u : List A) : After (Response d s) u = Response d (Run d s u) :=
  funext (fun v => congrArg d.see (concatenate d u v s))

theorem determines (s : H) (b : List A → O) :
    Replies (Response d s) b ↔ ∃ u, Response d (Run d s u) = b :=
  ⟨fun ⟨u,h⟩ => ⟨u,(follow d s u).symm.trans h⟩,fun ⟨u,h⟩ => ⟨u,(follow d s u).trans h⟩⟩

variable {C D W : Type} (q : D → W → C)
def ExactMenu (available : C → C → Prop) :=
  ∀ x w c, Menu q x c ↔ available (q x w) c
def FullProduct :=
  ∀ a : D → C, (∀ i, Menu q i (a i)) → ∃ v, ∀ i, q i v = a i
def Batch :=
  ∀ w c d, (∀ i, q i w = c → Menu q i d) →
    ∃ v, (∀ i, q i w = c → q i v = d) ∧ (∀ i, q i w ≠ c → q i v = q i w)

def Locked (available : C → C → Prop) (c : C) := ∀ d, available c d → d = c

theorem exactLock {available : C → C → Prop} (h : ExactMenu q available) (x : D) (w : W) :
    Keeps q (Everyone D W) x w ↔ Locked available (q x w) := by
  constructor
  · intro k b a
    obtain ⟨v,p⟩ := (h x w b).mpr a
    exact p.symm.trans (k v).2
  · intro l v
    exact ⟨trivial,l _ ((h x w _).mp ⟨v,rfl⟩)⟩

/- One common alternative is enough to clear an entire type. Other types
   can be left alone. No simultaneous choice of different exits is used. -/
theorem batchVerdict (em : Decides) {available : C → C → Prop}
    (h : ExactMenu q available) (r : Batch q) (g : C) (x : D) (w : W) :
    Needs q (Everyone D W) g x w ↔ Locked available (q x w) := by
  constructor
  · intro n b t
    have a : ∀ i, q i w = q x w → Menu q i b := by
      intro i f
      apply (h i w b).mpr
      rw [f]
      exact t
    obtain ⟨v,p,l⟩ := r w (q x w) b a
    obtain ⟨y,_,s⟩ := (recurrence _ _ _ _ _).mp n v
    rcases em (q y w = q x w) with k|k
    · exact (p y k).symm.trans s
    · exact (k ((l y k).symm.trans s)).elim
  · intro b
    apply (recurrence _ _ _ _ _).mpr
    exact fun v => ⟨x,(exactLock q h x w).mpr b v⟩

theorem productBatch [cut : (p : Prop) → Decidable p] (p : FullProduct q) : Batch q := by
  intro w c d g
  let a := fun i => if q i w = c then d else q i w
  have e : ∀ i, Menu q i (a i) := by
    intro i
    rcases Decidable.em (q i w = c) with t|t
    · exact (show a i = d from if_pos t).symm ▸ g i t
    · exact ⟨w,(if_neg t).symm⟩
  obtain ⟨v,h⟩ := p a e
  exact ⟨v,fun i t => (h i).trans (if_pos t),fun i t => (h i).trans (if_neg t)⟩

def Idle (r : List A → O) := ∀ u, After r u = r

theorem idleCriterion (r : List A → O) : Locked Replies r ↔ Idle r :=
  ⟨fun l u => l _ ⟨u,rfl⟩,fun t _ ⟨u,p⟩ => p.symm.trans (t u)⟩

theorem responseLaw (em : Decides) (r : D → W → List A → O)
    (h : ExactMenu r Replies) (b : Batch r) (g : List A → O) (x : D) (w : W) :
    Needs r (Everyone D W) g x w ↔ Idle (r x w) :=
  (batchVerdict _ em h b _ _ _).trans (idleCriterion _)

open Shade
def Button : Device Shade Unit Shade :=
  ⟨id,fun c _ => match c with | red => blue | blue => red | gold => gold⟩

theorem colourSensor {a b : Shade} : Unseen Button a b ↔ a = b :=
  ⟨fun p => congrFun p [],fun h => congrArg (Response Button) h⟩

theorem moves (a b : Shade) : Mechanism a b ↔ ∃ u, Run Button a u = b := by
  constructor
  · intro h
    cases a <;> cases b <;>
      first | exact ⟨[],rfl⟩ | exact ⟨[()],rfl⟩ | exact (absurd h (by unfold Mechanism; decide))
  · rintro ⟨u,rfl⟩
    induction u generalizing a with
    | nil => exact Iff.rfl
    | cons i _ ih =>
      have s : Mechanism a (Button.step a i) := by cases i; cases a <;> unfold Mechanism <;> decide
      exact Iff.trans s (ih (Button.step a i))

def BenchReadings (p : D → W → Shade) (i : D) (v : W) := Response Button (p i v)
theorem calibratedButton {p : D → W → Shade} (a : ExactMenu p Mechanism) :
    ExactMenu (BenchReadings p) Replies := by
  intro x w c
  rw [show BenchReadings p x w = Response Button (p x w) from rfl,determines]
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨u,f⟩ := (moves _ _).mp ((a x w (p x v)).mp ⟨v,rfl⟩)
    exact ⟨u,congrArg (Response Button) f⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨v,f⟩ := (a x w _).mpr ((moves _ _).mpr ⟨u,rfl⟩)
    exact ⟨v,congrArg (Response Button) f⟩

end Bearer

#print axioms Bearer.Device
#print axioms Bearer.Run
#print axioms Bearer.Response
#print axioms Bearer.Unseen
#print axioms Bearer.Respects
#print axioms Bearer.respectsResponse
#print axioms Bearer.coarsest
#print axioms Bearer.concatenate
#print axioms Bearer.After
#print axioms Bearer.Replies
#print axioms Bearer.follow
#print axioms Bearer.determines
#print axioms Bearer.ExactMenu
#print axioms Bearer.FullProduct
#print axioms Bearer.Batch
#print axioms Bearer.Locked
#print axioms Bearer.exactLock
#print axioms Bearer.batchVerdict
#print axioms Bearer.productBatch
#print axioms Bearer.Idle
#print axioms Bearer.idleCriterion
#print axioms Bearer.responseLaw
#print axioms Bearer.Button
#print axioms Bearer.colourSensor
#print axioms Bearer.moves
#print axioms Bearer.BenchReadings
#print axioms Bearer.calibratedButton
