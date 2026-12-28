import Rotations

/- Suppose a finite bijection matches labels and we need it
   to respect a prescribed partial matching of the very same
   labels. Adjust it by transpositions, one source at a time. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}

theorem patch {X : Type} [Finite X] (R G : X → X → Prop)
    (first : ∀ {x y z}, R x y → R x z → y=z)
    (second : ∀ {x y z}, R x z → R y z → x=y)
    (good : ∀ {x y}, R x y → G x y)
    (rect : ∀ {x y z w}, G x y → G x w → G z y → G z w)
    (f : Equiv.Perm X) (p : ∀ x, G x (f x)) :
    ∃ g : Equiv.Perm X, (∀ x, G x (g x)) ∧ (∀ x y, R x y → g x = y) := by
  classical
  letI := Fintype.ofFinite X
  suffices ∀ s : Finset X, ∃ g : Equiv.Perm X, (∀ x, G x (g x)) ∧
      (∀ x ∈ s, ∀ y, R x y → g x = y) by
    obtain ⟨g,d,u⟩ := this Finset.univ
    exact ⟨g,d,fun x => u x (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨f,p,by simp⟩
  | @insert a s h ih =>
    obtain ⟨g,d,u⟩ := ih
    by_cases y : ∃ b, R a b
    · obtain ⟨b,e⟩ := y
      refine ⟨g.trans (Equiv.swap (g a) b),?_,?_⟩
      · intro x
        rw [Equiv.trans_apply,Equiv.swap_apply_def]
        split
        · rename_i w
          rw [g.injective w]
          exact good e
        split
        · rename_i v
          exact rect (good e) (d a) (v ▸ d x)
        exact d x
      intro x l z o
      rw [Equiv.trans_apply]
      rcases Finset.mem_insert.mp l with rfl|w
      · rw [Equiv.swap_apply_left,first e o]
      have ne : x ≠ a := fun y => h (y ▸ w)
      rw [Equiv.swap_apply_of_ne_of_ne (show g x ≠ g a from fun t => ne (g.injective t))
        (show g x ≠ b by rw [u x w z o];intro v;exact ne (second o (v.symm ▸ e)))]
      exact u x w z o
    refine ⟨g,d,?_⟩
    intro x l z o
    rcases Finset.mem_insert.mp l with rfl|w
    · exact (y ⟨_,o⟩).elim
    exact u x w z o

end Return.Circles.Inspection

/- A permutation of the set of potential next choices must
   preserve both labels nearby and proximity to earlier choices.
   All cycles under consideration have the same period on the two
   sides of the game. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}

def matched (S : Motion X) (f g : X → ℕ) (d : ℤ) :=
  ∃ p : Equiv.Perm X, ∀ x, alike S f g d x (p x)

theorem smaller (h : matched S f g d) (l : z ≤ d) : matched S f g z := by
  obtain ⟨p,w⟩ := h
  exact ⟨p,fun x t a => w x t (reduced a l)⟩

theorem adapt [Finite X] (h : fits S f g (2*d) A) (l : matched S f g (d-1)) :
    ∃ p : Equiv.Perm X, (∀ x, alike S f g (d-1) x (p x)) ∧
      ∀ x y, near_pair S A d x y → p x = y := by
  obtain ⟨p,w⟩ := l
  exact patch _ _ (fun e v => (bijective_here h e v).mp rfl)
    (fun e v => (bijective_here h e v).mpr rfl) (neighbours h)
    (fun a b c u y => (c u y).trans ((a u y).symm.trans (b u y))) p w

theorem step [Finite X] (s : samePeriod S) (h : fits S f g (2*d) A)
    (l : matched S f g (d-1)) (o : 0 ≤ d) :
    ∃ p : Equiv.Perm X, ∀ x, fits S f g d (insert (x,p x) A) := by
  obtain ⟨p,w,e⟩ := adapt h l
  have m : ∀ a ∈ A, ∀ z, close d z → ∀ x, S.go a.1 z=x ↔ S.go a.2 z=p x := by
    intro a v z c x
    have y := e _ _ ⟨a,v,z,c,rfl,rfl⟩
    rw [←y,Equiv.apply_eq_iff_eq]
  refine ⟨p,fun x => ⟨?_,?_⟩⟩
  · intro a v
    rcases mem_insert_iff.mp v with rfl|v
    · exact w _
    exact fun z u => h.1 _ v z (reduced u (by omega))
  intro a v b u z c
  rcases mem_insert_iff.mp v with rfl|v <;> rcases mem_insert_iff.mp u with rfl|u
  · exact s _ _ _
  · exact swap.trans ((m _ u _ (opposite c) x).trans swap.symm)
  · exact m _ v z c x
  exact h.2 _ v _ u z (reduced c (by omega))

end Return.Circles.Inspection

/- The converse of the extension step. To compare a longer walk
   play its midpoint, using the shorter bound on both pieces. One
   piece is shorter by a step when the endpoint carries a label. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}

theorem split_step (h : 1 ≤ d) (c : close (2*d) z) :
    ∃ t u, close d t ∧ close d u ∧ z=t+u := by
  unfold close at *
  by_cases a : 0 ≤ z
  · exact ⟨d,z-d,by omega,by omega,by omega⟩
  exact ⟨-d,z+d,by omega,by omega,by omega⟩

theorem split_word (h : 1 ≤ d) (c : close (2*d-1) z) :
    ∃ t u, close d t ∧ close (d-1) u ∧ z=t+u := by
  unfold close at *
  by_cases a : 0 < z
  · exact ⟨d,z-d,by omega,by omega,by omega⟩
  by_cases b : z < 0
  · exact ⟨-d,z+d,by omega,by omega,by omega⟩
  exact ⟨0,0,by omega,by omega,by omega⟩

variable {p : Equiv.Perm X}

theorem placed (h : ∀ x, fits S f g d (insert (x,p x) A)) (l : e ∈ A)
    (c : close d t) :
    S.go e.2 t = p (S.go e.1 t) :=
  ((h (S.go e.1 t)).2 e (mem_insert_of_mem _ l) _ (mem_insert _ _) t c).mp rfl

theorem shorter_play (o : 1 ≤ d) (h : ∀ x, fits S f g d (insert (x,p x) A)) :
    fits S f g (2*d) A ∧ matched S f g (d-1) := by
  refine ⟨⟨?_,?_⟩,p,fun x => (h x).1 _ (mem_insert _ _)⟩
  · intro e l z c
    obtain ⟨u,v,a,b,rfl⟩ := split_word o c
    rw [←S.add,←S.add,placed h l a]
    exact (h _).1 _ (mem_insert _ _) _ b
  intro e l y w z c
  obtain ⟨u,v,a,b,rfl⟩ := split_step o c
  rw [←S.add,←S.add,placed h l a]
  exact (h _).2 _ (mem_insert _ _) y (mem_insert_of_mem _ w) _ b

end Return.Circles.Inspection

/- A round selects a bijection of all positions, followed by
   one choice of a matched pair. Keep every chosen pair. At
   the end compare equality, successor and the individual labels.
   In a directed cycle the inverse successor is redundant. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}

def play (S : Motion X) (f g : X → ℕ) : ℕ → Set (X × X) → Prop
  | 0,A => fits S f g 1 A
  | n+1,A => ∃ p : Equiv.Perm X, ∀ x, play S f g n (insert (x,p x) A)

theorem board (h : play S f g n A) : fits S f g (jump n) A := by
  induction n generalizing A with
  | zero => exact h
  | succ n ih =>
    rw [play] at h
    obtain ⟨p,c⟩ := h
    rw [jump]
    exact (shorter_play (by have := positive n;omega)
      (p:=p) (fun x => ih (c x))).1

theorem needs_words (h : play S f g (n+1) A) : matched S f g (jump n - 1) := by
  rw [play] at h
  obtain ⟨p,c⟩ := h
  exact (shorter_play (by have := positive n;omega)
    (p:=p) (fun x => board (c x))).2

theorem suffices_words [Finite X] (s : samePeriod S)
    (h : fits S f g (jump (n+1)) A) (l : matched S f g (jump n - 1)) :
    play S f g (n+1) A := by
  induction n generalizing A with
  | zero =>
    rw [play]
    exact step s h l zero_le_one
  | succ n ih =>
    obtain ⟨p,w⟩ := step s (d:=jump (n+1)) h l (positive _).le
    rw [play]
    refine ⟨p,fun x => ih (w x) (smaller l ?_)⟩
    have := positive n
    rw [show jump (n+1)=2*jump n from rfl]
    omega

theorem game_exact [Finite X] (s : samePeriod S) (n : ℕ) :
    play S f g (n+1) ∅ ↔ matched S f g (jump n - 1) := by
  refine ⟨needs_words,fun l => suffices_words s ?_ l⟩
  simp [fits]

end Return.Circles.Inspection

/- First-order logic with exact counting quantifiers, one unary
   predicate for each letter and a binary relation for successor.
   Quantifier depth counts nesting. Formulas use variables in I. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}
variable {I : Type} [DecidableEq I] {V W : Set I} {σ τ : I → X}

inductive Test (I : Type) where
  | yes
  | colour (x : I) (j : ℕ)
  | eq (x y : I)
  | next (x y : I)
  | neg (p : Test I)
  | both (p q : Test I)
  | count (x : I) (n : ℕ) (p : Test I)

def depth : Test I → ℕ
  | .neg p => depth p
  | .both p q => max (depth p) (depth q)
  | .count _ _ p => depth p + 1
  | _ => 0

def within : Test I → Set I → Prop
  | .yes,_ => True
  | .colour x _,V => x ∈ V
  | .eq x y,V | .next x y,V => x ∈ V ∧ y ∈ V
  | .neg p,V => within p V
  | .both p q,V => within p V ∧ within q V
  | .count x _ p,V => within p (insert x V)

noncomputable def holds (S : Motion X) (f : X → ℕ) : Test I → (I → X) → Prop
  | .yes,_ => True
  | .colour x j,σ => f (σ x) = j
  | .eq x y,σ => σ x = σ y
  | .next x y,σ => S.go (σ x) 1 = σ y
  | .neg p,σ => ¬holds S f p σ
  | .both p q,σ => holds S f p σ ∧ holds S f q σ
  | .count x n p,σ => Nat.card {u : X // holds S f p (update σ x u)} = n

def equivalent (I : Type) [DecidableEq I] (S : Motion X) (f g : X → ℕ) (n : ℕ) :=
  ∀ φ : Test I, within φ ∅ → depth φ ≤ n →
    ∀ σ τ, holds S f φ σ ↔ holds S g φ τ

def existsAt (x : I) (p : Test I) := Test.neg (.count x 0 p)

theorem some_holds [Finite X] (p : Test I) (a : I) :
    holds S f (existsAt a p) σ ↔ ∃ u, holds S f p (update σ a u) := by
  change (Nat.card {u : X // holds S f p (update σ a u)} ≠ 0) ↔ _
  rw [←Nat.pos_iff_ne_zero,Nat.card_pos_iff]
  exact ⟨fun ⟨⟨u⟩,_⟩ => ⟨u.val,u.property⟩,
    fun ⟨u,h⟩ => ⟨⟨u,h⟩,inferInstance⟩⟩

theorem widen {p : Test I} (h : within p V) (l : V ⊆ W) : within p W := by
  induction p generalizing V W with
  | yes => trivial
  | colour => exact l h
  | eq | next => exact ⟨l h.1,l h.2⟩
  | neg _ ih => exact ih h l
  | both _ _ a b => exact ⟨a h.1 l,b h.2 l⟩
  | count _ _ _ ih => exact ih h (insert_subset_insert l)

theorem equal_number (P Q : X → Prop) (p : Equiv.Perm X) (h : ∀ x, P x ↔ Q (p x)) :
    Nat.card {x // P x} = Nat.card {x // Q x} :=
  Nat.card_congr (Equiv.subtypeEquiv p h)

end Return.Circles.Inspection

/- Count the witnesses on each side via the announced bijection.
   This direction allows any number of variables and arbitrarily
   many Boolean connectives at the given depth. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}
variable {I : Type} [DecidableEq I] {V W : Set I} {σ τ : I → X}

def paired (A : Set (X × X)) (V : Set I) (σ τ : I → X) :=
  ∀ i ∈ V, (σ i,τ i) ∈ A

theorem push (p : paired A V σ τ) (a : I) (x y : X) :
    paired (insert (x,y) A) (insert a V) (update σ a x) (update τ a y) := by
  intro i h
  by_cases e : i = a
  · rw [e,update_same,update_same]
    exact mem_insert _ _
  rw [update_noteq e,update_noteq e]
  exact mem_insert_of_mem _ (p i ((mem_insert_iff.mp h).resolve_left e))

theorem indistinct (φ : Test I) (v : within φ V) (h : play S f g n A)
    (l : depth φ ≤ n) (p : paired A V σ τ) : holds S f φ σ ↔ holds S g φ τ := by
  induction φ generalizing n A V σ τ with
  | yes => exact Iff.rfl
  | colour i j =>
    have u := positive n
    have a := (board h).1 _ (p i v) 0 (by unfold close;omega)
    rw [S.zero,S.zero] at a
    exact iff_of_eq (congrArg (fun e => e=j) a)
  | eq i j =>
    have u := positive n
    have a := (board h).2 _ (p i v.1) _ (p j v.2) 0 (by unfold close;omega)
    rw [S.zero,S.zero] at a
    exact a
  | next i j =>
    have u := positive n
    exact (board h).2 _ (p i v.1) _ (p j v.2) 1 (by unfold close;omega)
  | neg _ ih => exact not_congr (ih v h l p)
  | both _ _ ih iy =>
    rw [depth] at l
    exact and_congr (ih v.1 h (by omega) p) (iy v.2 h (by omega) p)
  | count a k t ih =>
    rw [depth] at l
    cases n with
    | zero => omega
    | succ n =>
      rw [play] at h
      obtain ⟨u,b⟩ := h
      have e : Nat.card {x : X // holds S f t (update σ a x)} =
          Nat.card {x : X // holds S g t (update τ a x)} :=
        equal_number _ _ u (fun x => ih v (b x) (by omega) (push p a x (u x)))
      exact Iff.of_eq (congrArg (fun m => m=k) e)

theorem game_agreement (h : play S f g n ∅) : equivalent I S f g n :=
  fun φ v l _ _ => indistinct φ v h l (fun _ e => e.elim)

end Return.Circles.Inspection

/- Three variable names suffice for every bounded displacement.
   Split the walk in two and use the spare name for its midpoint.
   A subformula can reuse the name of its unused endpoint. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}
variable {I : Type} [DecidableEq I] {V W : Set I} {σ τ : I → X}

def spare (I : Type) := ∀ i j : I, ∃ a, i ≠ a ∧ j ≠ a

theorem three : spare (Fin 3) := by unfold spare;decide

theorem walk_test (q : spare I) (h : close (jump n) z) (i j : I) :
    ∃ φ : Test I, within φ {i,j} ∧ depth φ ≤ n ∧
    ∀ {X : Type} [Finite X] (S : Motion X) (f : X → ℕ) (σ : I → X),
      holds S f φ σ ↔ S.go (σ i) z = σ j := by
  induction n generalizing i j z with
  | zero =>
    rw [jump] at h
    unfold close at h
    by_cases p : z=0
    · refine ⟨.eq i j,by simp [within],le_refl _,?_⟩
      intro X _ S _ σ
      simp only [p,S.zero,holds]
    by_cases b : z=1
    · refine ⟨.next i j,by simp [within],le_refl _,?_⟩
      intro X _ S _ σ
      rw [b];exact Iff.rfl
    refine ⟨.next j i,by simp [within],le_refl _,?_⟩
    intro X _ S _ σ
    rw [show z= -1 by omega]
    exact swap
  | succ n ih =>
    rw [jump] at h
    obtain ⟨t,u,b,c,rfl⟩ := split_step (by have := positive n;omega) h
    obtain ⟨a,l,r⟩ := q i j
    obtain ⟨φ,x,p,y⟩ := ih b i a
    obtain ⟨ψ,m,o,w⟩ := ih c a j
    refine ⟨existsAt a (.both φ ψ),?_,?_,?_⟩
    · refine ⟨widen x ?_,widen m ?_⟩
      · simp [insert_subset_iff]
      simp [insert_subset_iff]
    · change max (depth φ) (depth ψ) + 1 ≤ n+1
      omega
    intro X _ S _ σ
    rw [some_holds,←S.add]
    simp only [holds,y,w,update_same,update_noteq l,update_noteq r]
    exact ⟨fun ⟨k,v,d⟩ => by rwa [v],fun e => ⟨_,rfl,e⟩⟩

end Return.Circles.Inspection

/- Each offset of the word around a fixed position is described
   without counting, apart from the existential abbreviation.
   Conjoin these tests, retaining only the centre as a free name. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}
variable {I : Type} [DecidableEq I] {V W : Set I} {σ τ : I → X}

def spots (I : Type) [DecidableEq I] (n : ℕ) (d : ℤ) :=
  ∀ z, close d z → ∀ (i : I) (k : ℕ),
  ∃ φ : Test I, within φ {i} ∧ depth φ ≤ n ∧
    ∀ {X : Type} [Finite X] (S : Motion X) (f : X → ℕ) (σ : I → X),
      holds S f φ σ ↔ f (S.go (σ i) z) = k

theorem zero_spots (I : Type) [DecidableEq I] : spots I 0 0 := by
  intro z h i k
  refine ⟨.colour i k,by simp [within],le_refl _,?_⟩
  intro X _ S f σ
  rw [show z=0 by unfold close at h;omega,S.zero]
  exact Iff.rfl

theorem logarithmic (q : spare I) (n : ℕ) : spots I n (jump n-1) := by
  induction n with
  | zero => exact zero_spots I
  | succ n ih =>
    intro z h i k
    rw [jump] at h
    obtain ⟨t,u,b,c,rfl⟩ := split_word (by have := positive n;omega) h
    obtain ⟨a,l,_⟩ := q i i
    obtain ⟨φ,x,p,y⟩ := walk_test q b i a
    obtain ⟨ψ,m,o,w⟩ := ih _ c a k
    refine ⟨existsAt a (.both φ ψ),?_,?_,?_⟩
    · exact ⟨widen x (by simp [insert_subset_iff]),widen m (by simp)⟩
    · change max (depth φ) (depth ψ) + 1 ≤ n+1
      omega
    intro X _ S f σ
    rw [some_holds,←S.add]
    simp only [holds,y,w,update_same,update_noteq l]
    exact ⟨fun ⟨j,v,d⟩ => by rwa [v],fun e => ⟨_,rfl,e⟩⟩

abbrev Strip (d : ℤ) := {z : ℤ // close d z} → ℕ

def fragment (S : Motion X) (f : X → ℕ) (d : ℤ) (x : X) : Strip d :=
  fun z => f (S.go x z.val)

theorem checklist (h : spots I n d) (w : Strip d) (i : I) (s : Finset ℤ)
    (l : ∀ z ∈ s, close d z) :
    ∃ φ : Test I, within φ {i} ∧ depth φ ≤ n ∧
      ∀ {X : Type} [Finite X] (S : Motion X) (f : X → ℕ) (σ : I → X),
        holds S f φ σ ↔ ∀ z ∈ s, ∀ e : close d z, f (S.go (σ i) z) = w ⟨z,e⟩ := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.yes,trivial,zero_le _,?_⟩
    intro X _ S f σ
    simp [holds]
  | @insert z s _ ih =>
    have b := l z (Finset.mem_insert_self z _)
    obtain ⟨φ,x,p,y⟩ := h z b i (w ⟨z,b⟩)
    obtain ⟨ψ,m,o,v⟩ := ih (fun z u => l _ (Finset.mem_insert_of_mem u))
    refine ⟨.both φ ψ,⟨x,m⟩,max_le p o,?_⟩
    intro X _ S f σ
    rw [holds,y,v]
    constructor
    · rintro ⟨a,u⟩ t g e
      rcases Finset.mem_insert.mp g with rfl|g
      · exact a
      exact u _ g e
    intro a
    exact ⟨a _ (Finset.mem_insert_self _ _) b,fun t u => a t (Finset.mem_insert_of_mem u)⟩

end Return.Circles.Inspection

/- One outer counting quantifier reads the number of occurrences
   of a specified word. The variables inside the counted formula
   may be reused. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}
variable {I : Type} [DecidableEq I] {V W : Set I} {σ τ : I → X}

theorem whole (h : spots I n d) (w : Strip d) (i : I) :
    ∃ φ : Test I, within φ {i} ∧ depth φ ≤ n ∧
      ∀ {X : Type} [Finite X] (S : Motion X) (f : X → ℕ) (σ : I → X),
        holds S f φ σ ↔ fragment S f d (σ i) = w := by
  obtain ⟨φ,x,p,y⟩ := checklist h w i (Finset.Icc (-d) d)
    (fun _ a => Finset.mem_Icc.mp a)
  refine ⟨φ,x,p,?_⟩
  intro X _ S f σ
  rw [y]
  exact ⟨fun a => funext fun z => a z.val (Finset.mem_Icc.mpr z.property) z.property,
    fun a z _ e => congrFun a ⟨z,e⟩⟩

theorem counting (h : spots I n d) (w : Strip d) (i : I) (k : ℕ) :
    ∃ φ : Test I, within φ ∅ ∧ depth φ ≤ n+1 ∧
      ∀ {X : Type} [Finite X] (S : Motion X) (f : X → ℕ) (σ : I → X),
        holds S f φ σ ↔ Nat.card {x // fragment S f d x = w} = k := by
  obtain ⟨φ,x,p,y⟩ := whole h w i
  refine ⟨.count i k φ,by rw [within];exact widen x (show ({i} : Set I) ⊆ insert i ∅ from singleton_subset_iff.mpr (mem_insert _ _)),Nat.succ_le_succ p,?_⟩
  intro X _ S f σ
  simp only [holds,y,update_same]

theorem permute_fibres {Y : Type} [Finite X] (v u : X → Y)
    (e : ∀ y, Nat.card {x // v x = y} = Nat.card {x // u x = y}) :
    ∃ p : Equiv.Perm X, ∀ x, v x = u (p x) := by
  let w : ∀ y, {x // v x = y} ≃ {x // u x = y} :=
    fun y => Classical.choice (Finite.card_eq.mp (e y))
  let p := ((Equiv.sigmaFiberEquiv v).symm.trans (Equiv.sigmaCongrRight w)).trans
    (Equiv.sigmaFiberEquiv u)
  exact ⟨p,fun x => (w (v x) ⟨x,rfl⟩).property.symm⟩

theorem counts_imply [Finite X] (h : spots I n d) (i : I)
    (e : equivalent I S f g (n+1)) : matched S f g d := by
  have a : ∀ w : Strip d, Nat.card {x // fragment S f d x = w} =
      Nat.card {x // fragment S g d x = w} := by
    intro w
    cases isEmpty_or_nonempty X with
    | inl v => exact Nat.card_congr (Equiv.equivOfIsEmpty _ _)
    | inr v =>
      obtain ⟨x⟩ := v
      obtain ⟨φ,q,b,y⟩ := counting h w i (Nat.card {x // fragment S g d x = w})
      have l := e φ q b (fun _ => x) (fun _ => x)
      rw [y,y] at l
      exact l.mpr rfl
  obtain ⟨p,r⟩ := permute_fibres _ _ a
  exact ⟨p,fun x z c => congrFun (r x) ⟨z,c⟩⟩

end Return.Circles.Inspection

/- The exact radius for arbitrary counting logic on finite directed
   cycles. Compare Libkin, LICS 1998, Theorem 5.3 on Hanf rank.
   Here three variable names recover the entire local distribution. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}
variable {I : Type} [DecidableEq I] {V W : Set I} {σ τ : I → X}

theorem three_iff [Finite X] (s : samePeriod S) (n : ℕ) :
    equivalent (Fin 3) S f g (n+1) ↔ matched S f g (jump n-1) :=
  ⟨counts_imply (logarithmic three n) 0,fun e => game_agreement ((game_exact s n).mpr e)⟩

theorem all_names [Finite X] (s : samePeriod S) (n : ℕ)
    (e : equivalent (Fin 3) S f g (n+1)) : equivalent I S f g (n+1) :=
  game_agreement ((game_exact s n).mpr ((three_iff s n).mp e))

theorem unrestricted_iff [Finite X] (s : samePeriod S) (n : ℕ) :
    equivalent ℕ S f g (n+1) ↔ matched S f g (jump n-1) := by
  have a : spare ℕ := fun i j => ⟨max i j+1,by omega,by omega⟩
  exact ⟨counts_imply (logarithmic a n) 0,fun e => game_agreement ((game_exact s n).mpr e)⟩

theorem zero_rank : equivalent I S f g 0 := by
  have w : play S f g 0 ∅ := by simp [play,fits]
  exact game_agreement w

end Return.Circles.Inspection

#print axioms Return.Circles.Inspection.patch
#print axioms Return.Circles.Inspection.smaller
#print axioms Return.Circles.Inspection.adapt
#print axioms Return.Circles.Inspection.step
#print axioms Return.Circles.Inspection.split_step
#print axioms Return.Circles.Inspection.split_word
#print axioms Return.Circles.Inspection.placed
#print axioms Return.Circles.Inspection.shorter_play
#print axioms Return.Circles.Inspection.board
#print axioms Return.Circles.Inspection.needs_words
#print axioms Return.Circles.Inspection.suffices_words
#print axioms Return.Circles.Inspection.game_exact
#print axioms Return.Circles.Inspection.some_holds
#print axioms Return.Circles.Inspection.widen
#print axioms Return.Circles.Inspection.equal_number
#print axioms Return.Circles.Inspection.push
#print axioms Return.Circles.Inspection.indistinct
#print axioms Return.Circles.Inspection.game_agreement
#print axioms Return.Circles.Inspection.three
#print axioms Return.Circles.Inspection.walk_test
#print axioms Return.Circles.Inspection.zero_spots
#print axioms Return.Circles.Inspection.logarithmic
#print axioms Return.Circles.Inspection.checklist
#print axioms Return.Circles.Inspection.whole
#print axioms Return.Circles.Inspection.counting
#print axioms Return.Circles.Inspection.permute_fibres
#print axioms Return.Circles.Inspection.counts_imply
#print axioms Return.Circles.Inspection.three_iff
#print axioms Return.Circles.Inspection.all_names
#print axioms Return.Circles.Inspection.unrestricted_iff
#print axioms Return.Circles.Inspection.zero_rank
