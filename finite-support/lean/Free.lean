import Lean

/- Shared construction. Starting with all cofinite sets, extend the filter
   until it decides every subset of the natural numbers. Uses classical
   choice. TheoremIV uses this only for the negative direction. -/
namespace Possibility

structure Free where
  large : (Nat → Prop) → Prop
  tail : ∀ n : Nat, large (fun i => n ≤ i)
  up : ∀ {p q : Nat → Prop}, large p → (∀ i, p i → q i) → large q
  meet : ∀ {p q : Nat → Prop}, large p → large q → large (fun i => p i ∧ q i)
  neg : ∀ p : Nat → Prop, large (fun i => ¬ p i) ↔ ¬ large p

namespace Construction
abbrev Family := (Nat → Prop) → Prop
def Sub (A B : Family) := ∀ p, A p → B p
infix:50 " ⊑ₚ " => Sub

theorem refl (A : Family) : A ⊑ₚ A := fun _ h => h
theorem trans {A B C : Family} (h : A ⊑ₚ B) (k : B ⊑ₚ C) : A ⊑ₚ C := fun p hp => k p (h p hp)
theorem eq {A B : Family} (h : A ⊑ₚ B) (k : B ⊑ₚ A) : A = B :=
  funext fun p => propext ⟨h p, k p⟩

def start : Family := fun p => ∃ n : Nat, ∀ i, n ≤ i → p i
def join (s : Family → Prop) : Family := fun p => ∃ A, s A ∧ A p

inductive Built (e : Family → Family) : Family → Prop where
  | base : Built e start
  | step {A} : Built e A → Built e (e A)
  | union (s : Family → Prop) (ne : ∃ A, s A) (hs : ∀ A, s A → Built e A) : Built e (join s)

-- A tower of successive choices is a chain, even at limit stages.
def Good (e : Family → Family) (A : Family) :=
  ∀ B, Built e B → B ⊑ₚ A ∨ e A ⊑ₚ B

variable {e : Family → Family} (inc : ∀ A, A ⊑ₚ e A)

theorem bottom {A} (h : Built e A) : start ⊑ₚ A := by
  induction h with
  | base => exact refl start
  | @step A _ ih => exact trans ih (inc A)
  | union s ne _ ih =>
    obtain ⟨B, hb⟩ := ne
    exact fun p hp => ⟨B, hb, ih B hb p hp⟩

theorem goodOf {A} (ha : Built e A)
    (prev : ∀ B, Built e B → B ⊑ₚ A → ¬ A ⊑ₚ B → Good e B) : Good e A := by
  intro B h
  induction h with
  | base => exact Or.inl (bottom inc ha)
  | @step B hb ih =>
    cases ih with
    | inr h => exact Or.inr (trans h (inc B))
    | inl h =>
      by_cases k : A ⊑ₚ B
      · rw [eq k h]
        exact Or.inr (refl _)
      · exact Or.inl ((prev B hb h k A ha).resolve_left k)
  | union s _ _ ih =>
    by_cases k : ∀ B, s B → B ⊑ₚ A
    · left
      rintro p ⟨C, hc, hp⟩
      exact k C hc p hp
    · right
      apply Classical.byContradiction
      intro h
      apply k
      intro C hc
      exact (ih C hc).resolve_right (fun t => h (fun p hp => ⟨C, hc, t p hp⟩))

theorem strong {A} (ha : Built e A) : ∀ B, Built e B → B ⊑ₚ A → Good e B := by
  induction ha with
  | base =>
    intro B hb h
    rw [eq h (bottom inc hb)]
    exact goodOf inc .base (fun _ hc _ k => (k (bottom inc hc)).elim)
  | @step A ha ih =>
    intro B hb h
    cases ih A ha (refl A) B hb with
    | inl k => exact ih B hb k
    | inr k =>
      rw [eq h k]
      apply goodOf inc (.step ha)
      intro C hc _ n
      exact ih C hc ((ih A ha (refl A) C hc).resolve_right n)
  | union s _ hs ih =>
    intro B hb h
    apply goodOf inc hb
    intro C hc _ n
    apply Classical.byContradiction
    intro no
    apply n
    refine trans h ?_
    rintro p ⟨D, hd, hp⟩
    have t := ih D hd D (hs D hd) (refl D) C hc
    exact (t.resolve_left (fun l => no (ih D hd C hc l))) p (inc D p hp)

theorem chain {A B} (ha : Built e A) (hb : Built e B) : A ⊑ₚ B ∨ B ⊑ₚ A :=
  (strong inc hb B hb (refl B) A ha).imp_right (trans (inc B))

structure Proper (A : Family) : Prop where
  tail : ∀ n : Nat, A (fun i => n ≤ i)
  up : ∀ {p q : Nat → Prop}, A p → (∀ i, p i → q i) → A q
  meet : ∀ {p q : Nat → Prop}, A p → A q → A (fun i => p i ∧ q i)
  nonempty : ∀ p, A p → ∃ i, p i

def Strict (A B : Family) := Proper B ∧ A ⊑ₚ B ∧ ¬ B ⊑ₚ A

open Classical in
noncomputable def grow (A : Family) : Family :=
  if h : ∃ B, Strict A B then Classical.choose h else A

theorem grows (A : Family) : A ⊑ₚ grow A := by
  unfold grow
  split
  next h => exact (Classical.choose_spec h).2.1
  next => exact refl A

theorem properBuilt {A} (ha : Built grow A) : Proper A := by
  induction ha with
  | base =>
    constructor
    · exact fun n => ⟨n, fun _ h => h⟩
    · rintro p q ⟨n, hn⟩ k
      exact ⟨n, fun i h => k i (hn i h)⟩
    · rintro p q ⟨n, hn⟩ ⟨m, hm⟩
      exact ⟨max n m, fun i h =>
        ⟨hn i (Nat.le_trans (Nat.le_max_left _ _) h),
         hm i (Nat.le_trans (Nat.le_max_right _ _) h)⟩⟩
    · rintro p ⟨n, hn⟩
      exact ⟨n, hn n (Nat.le_refl n)⟩
  | step _ ih =>
    unfold grow
    split
    next h => exact (Classical.choose_spec h).1
    next => exact ih
  | union s ne hs ih =>
    constructor
    · obtain ⟨B, hb⟩ := ne
      exact fun n => ⟨B, hb, (ih B hb).tail n⟩
    · rintro p q ⟨B, hb, h⟩ k
      exact ⟨B, hb, (ih B hb).up h k⟩
    · rintro p q ⟨B, hb, h⟩ ⟨C, hc, k⟩
      cases chain grows (hs B hb) (hs C hc) with
      | inl l => exact ⟨C, hc, (ih C hc).meet (l p h) k⟩
      | inr l => exact ⟨B, hb, (ih B hb).meet h (l q k)⟩
    · rintro p ⟨B, hb, h⟩
      exact (ih B hb).nonempty p h

theorem maximal : ∃ A, Proper A ∧ ¬ ∃ B, Strict A B := by
  let A := join (Built grow)
  have ha : Built grow A := .union (Built grow) ⟨start, .base⟩ (fun _ h => h)
  refine ⟨A, properBuilt ha, ?_⟩
  intro h
  have k : grow A ⊑ₚ A := fun p hp => ⟨grow A, .step ha, hp⟩
  unfold grow at k
  rw [dif_pos h] at k
  exact (Classical.choose_spec h).2.2 k

-- Adding the complement of p is safe whenever the filter lacks p.
theorem decideSets {A : Family} (ha : Proper A) (mx : ¬ ∃ B, Strict A B)
    (p : Nat → Prop) : A (fun i => ¬ p i) ↔ ¬ A p := by
  constructor
  · intro h k
    obtain ⟨i, u, v⟩ := ha.nonempty _ (ha.meet h k)
    exact u v
  intro hp
  let B : Family := fun q => A (fun i => ¬ p i → q i)
  have ab : A ⊑ₚ B := fun _ h => ha.up h (fun _ hi _ => hi)
  have hb : Proper B := by
    constructor
    · exact fun n => ab _ (ha.tail n)
    · intro q r h k
      exact ha.up h (fun i hi hn => k i (hi hn))
    · intro q r h k
      exact ha.up (ha.meet h k) (fun _ hi hn => ⟨hi.1 hn, hi.2 hn⟩)
    · intro q h
      apply Classical.byContradiction
      intro n
      exact hp (ha.up h (fun i hi => Classical.byContradiction
        (fun np => n ⟨i, hi np⟩)))
  have ba : B ⊑ₚ A := Classical.byContradiction (fun k => mx ⟨B, hb, ab, k⟩)
  exact ba _ (ha.up (ha.tail 0) (fun _ _ hi => hi))

end Construction

open Construction in
theorem free_exists : Nonempty Free := by
  obtain ⟨A, ha, mx⟩ := maximal
  exact ⟨⟨A, ha.tail, ha.up, ha.meet, decideSets ha mx⟩⟩

end Possibility
#print axioms Possibility.free_exists
