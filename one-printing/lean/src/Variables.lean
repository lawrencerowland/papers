import Counting

/- With two names, reuse the last one for a single neighbouring
   position. The test reaches distance n in n nested choices. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}
variable {I : Type} [DecidableEq I] {V W : Set I} {σ τ : I → X}

theorem one_step (h : close 1 z) (i j : I) :
  ∃ φ : Test I, within φ {i,j} ∧ depth φ ≤ 0 ∧
  ∀ {X : Type} [Finite X] (S : Motion X) (f : X → ℕ) (σ : I → X),
    holds S f φ σ ↔ S.go (σ i) z = σ j := by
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

theorem take_one (h : close ((n+1:ℕ):ℤ) z) :
    ∃ t u, close 1 t ∧ close n u ∧ z=t+u := by
  unfold close at *
  by_cases a : 0 ≤ z
  · by_cases b : z=0
    · exact ⟨0,0,by omega,by omega,by omega⟩
    exact ⟨1,z-1,by omega,by omega,by omega⟩
  exact ⟨-1,z+1,by omega,by omega,by omega⟩

theorem linear (n : ℕ) : spots (Fin 2) n n := by
  induction n with
  | zero => exact zero_spots _
  | succ n ih =>
    intro z h i k
    obtain ⟨t,u,b,c,rfl⟩ := take_one h
    have q : ∀ i : Fin 2, ∃ a, i ≠ a := by decide
    obtain ⟨a,l⟩ := q i
    obtain ⟨φ,x,p,y⟩ := one_step b i a
    obtain ⟨ψ,m,o,w⟩ := ih _ c a k
    refine ⟨existsAt a (.both φ ψ),?_,?_,?_⟩
    · exact ⟨widen x (by simp [insert_subset_iff]),widen m (by simp)⟩
    · change max (depth φ) (depth ψ) + 1 ≤ n+1
      omega
    intro X _ S f σ
    rw [some_holds,←S.add]
    simp only [holds,y,w,update_same,update_noteq l]
    exact ⟨fun ⟨j,v,d⟩ => by rwa [v],fun e => ⟨_,rfl,e⟩⟩

end Return.Circles.Inspection

/- After rebinding one of two variables there is at most one
   previous position left. Preserve its immediate neighbours,
   then match the remaining positions by their shorter words. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}
variable {I : Type} [DecidableEq I] {V W : Set I} {σ τ : I → X}

def anchor (S : Motion X) (x y : X) (p : Equiv.Perm X) :=
  ∀ z, close 1 z → ∀ u, S.go x z = u ↔ S.go y z = p u

theorem keep_one [Finite X] (s : samePeriod S)
    (h : alike S f g (n+1:ℕ) x y) (l : matched S f g n) :
    ∃ p : Equiv.Perm X, (∀ u, alike S f g n u (p u)) ∧ anchor S x y p := by
  have b : fits S f g (2*1) {(x,y)} := by
    constructor
    · rintro _ e
      rw [mem_singleton_iff.mp e]
      exact fun _ a => h _ (reduced a (by omega))
    intro u a v b z _
    rw [mem_singleton_iff.mp a,mem_singleton_iff.mp b]
    exact s _ _ _
  have o : ∀ {u v}, near_pair S {(x,y)} 1 u v → alike S f g n u v := by
    rintro _ _ ⟨e,p,t,c,rfl,rfl⟩ z k
    rw [mem_singleton_iff.mp p,S.add,S.add]
    exact h _ (by unfold close at *;omega)
  obtain ⟨p,z⟩ := l
  obtain ⟨a,m,e⟩ := patch (near_pair S {(x,y)} 1) (alike S f g n)
    (fun k w => (bijective_here b k w).mp rfl)
    (fun k w => (bijective_here b k w).mpr rfl) o
    (fun a b c u y => (c u y).trans ((a u y).symm.trans (b u y))) p z
  refine ⟨a,m,fun t u v => ?_⟩
  have y0 : a (S.go x t) = S.go y t := e _ _ ⟨(x,y),rfl,t,u,rfl,rfl⟩
  rw [←y0,Equiv.apply_eq_iff_eq]

def frame (S : Motion X) (f g : X → ℕ) (n : ℕ) (V : Set I) (σ τ : I → X) :=
  (∀ i ∈ V, alike S f g n (σ i) (τ i)) ∧
    ∀ i ∈ V, ∀ j ∈ V, ∀ z, close 1 z → (S.go (σ i) z = σ j ↔ S.go (τ i) z = τ j)

variable {W0 : Set (Fin 2)} {σ' τ' : Fin 2 → X}

theorem keep_names [Finite X] (s : samePeriod S)
    (h : frame S f g (n+1) W0 σ' τ') (l : matched S f g n) (i : Fin 2) :
    ∃ p : Equiv.Perm X, (∀ u, alike S f g n u (p u)) ∧
      (∀ j ∈ W0, j ≠ i → anchor S (σ' j) (τ' j) p) := by
  by_cases a : ∃ j ∈ W0, j ≠ i
  · obtain ⟨j,b,v⟩ := a
    obtain ⟨p,q,y⟩ := keep_one s (h.1 _ b) l
    have d : ∀ i j k : Fin 2, j ≠ i → k ≠ i → k = j := by decide
    exact ⟨p,q,fun k _ z => by rw [d i j k v z];exact y⟩
  obtain ⟨p,q⟩ := l
  exact ⟨p,q,fun k e y => (a ⟨k,e,y⟩).elim⟩

end Return.Circles.Inspection

/- Rebind one name. Equality and each directed successor edge
   are preserved, including a loop on a one-place cycle. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}
variable {I : Type} [DecidableEq I] {V W : Set I} {σ τ : I → X}
variable {W0 : Set (Fin 2)} {σ' τ' : Fin 2 → X}

theorem rebinding [Finite X] (s : samePeriod S) (i : Fin 2)
    (h : frame S f g (n+1) W0 σ' τ') (l : matched S f g n) :
    ∃ p : Equiv.Perm X, ∀ u, frame S f g n (insert i W0)
       (update σ' i u) (update τ' i (p u)) := by
  obtain ⟨p,a,y⟩ := keep_names s h l i
  refine ⟨p,fun u => ⟨?_,?_⟩⟩
  · intro j k
    by_cases e : j=i
    · rw [e,update_same,update_same];exact a u
    rw [update_noteq e,update_noteq e]
    exact fun _ b => h.1 j ((mem_insert_iff.mp k).resolve_left e) _ (reduced b (by omega))
  intro j m k b t c
  by_cases e : j=i
  · rw [e,update_same,update_same]
    by_cases d : k=i
    · rw [d,update_same,update_same];exact s _ _ _
    rw [update_noteq d,update_noteq d]
    exact swap.trans ((y k ((mem_insert_iff.mp b).resolve_left d) d (-t)
      (opposite c) u).trans swap.symm)
  have w := (mem_insert_iff.mp m).resolve_left e
  rw [update_noteq e,update_noteq e]
  by_cases d : k=i
  · rw [d,update_same,update_same];exact y j w e t c u
  rw [update_noteq d,update_noteq d]
  exact h.2 _ w _ ((mem_insert_iff.mp b).resolve_left d) t c

theorem two_agree [Finite X] (s : samePeriod S) (φ : Test (Fin 2))
    (h : frame S f g n W0 σ' τ') (u : matched S f g ((n:ℤ)-1))
    (v : within φ W0) (l : depth φ ≤ n) : holds S f φ σ' ↔ holds S g φ τ' := by
  induction φ generalizing n W0 σ' τ' with
  | yes => exact Iff.rfl
  | colour i j =>
    have a := h.1 i v 0 (by unfold close;omega)
    rw [S.zero,S.zero] at a
    exact Iff.of_eq (congrArg (fun e => e=j) a)
  | eq i j =>
    have a := h.2 i v.1 j v.2 0 (by unfold close;omega)
    rw [S.zero,S.zero] at a
    exact a
  | next i j => exact h.2 i v.1 j v.2 1 (by unfold close;omega)
  | neg _ ih => exact not_congr (ih h u v l)
  | both _ _ ih iy =>
    rw [depth] at l
    exact and_congr (ih h u v.1 (by omega)) (iy h u v.2 (by omega))
  | count a k t ih =>
    rw [depth] at l
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨p,w⟩ := rebinding s a h (smaller u (by omega))
      have e : Nat.card {x : X // holds S f t (update σ' a x)} =
          Nat.card {x : X // holds S g t (update τ' a x)} :=
        equal_number _ _ p (fun x => ih (w x) (smaller u (by omega)) v (by omega))
      exact Iff.of_eq (congrArg (fun m => m=k) e)

theorem two_iff [Finite X] (s : samePeriod S) (n : ℕ) :
    equivalent (Fin 2) S f g (n+1) ↔ matched S f g n := by
  refine ⟨counts_imply (linear n) 0,fun p φ a b σ τ => ?_⟩
  exact two_agree s φ (n:=n+1) (by simp [frame]) (smaller p (by omega)) a b

end Return.Circles.Inspection

/- Align a centred inspection with the first place in the
   corresponding forward word. This changes neither multiplicity. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}

def directed (S : Motion X) (f g : X → ℕ) (a : ℤ) :=
  ∃ p : Equiv.Perm X, ∀ x z, 0 ≤ z → z ≤ a → f (S.go x z) = g (S.go (p x) z)

theorem centre : matched S f g d ↔ directed S f g (2*d) := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨((rotate S d).trans p).trans (rotate S (-d)),fun x z a b => ?_⟩
    change _ = g (S.go (S.go (p (S.go x d)) (-d)) z)
    have w := h (S.go x d) (-d+z) (by unfold close;omega)
    rw [S.add,show d+(-d+z)=z by omega] at w
    rw [S.add]
    exact w
  rintro ⟨p,h⟩
  refine ⟨((rotate S (-d)).trans p).trans (rotate S d),fun x z a => ?_⟩
  change _ = g (S.go (S.go (p (S.go x (-d))) d) z)
  unfold close at a
  have w := h (S.go x (-d)) (d+z) (by omega) (by omega)
  rw [S.add,show -d+(d+z)=z by omega] at w
  rw [S.add]
  exact w

def each (B : Budget) (M N : Script) (r : ℕ → ℤ) :=
  ∀ i, matched (turn (B i)) (label B M i) (label B N i) (r i)

theorem centre_iff (h : respects B M) (l : respects B N) {r : ℕ → ℤ}
    (u : ∀ i, (R0 i:ℤ) = 2*r i) :
    each B M N r ↔ same_decks B R0 M N := by
  unfold each same_decks
  apply forall_congr'
  intro i
  rw [centre]
  simp only [directed,read_at h,read_at l,u]

end Return.Circles.Inspection

/- With two variable names the radius after the first count grows
   linearly. With three it is exponential. Compare full words at
   the positive rank prescribed separately on each wheel. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}

def test_at (I : Type) [DecidableEq I] (B R0 : Budget) (M N : Script) :=
  ∀ i, equivalent I (turn (B i)) (label B M i) (label B N i) (R0 i + 1)

def twice (R0 : Budget) : Budget := fun i => 2*R0 i

def exponential (R0 : Budget) : Budget := fun i => 2*(jump (R0 i)-1).toNat

theorem two_length (h : respects B M) (l : respects B N) :
    test_at (Fin 2) B R0 M N ↔ same_decks B (twice R0) M N := by
  have y : ∀ i, (twice R0 i:ℤ) = 2*(R0 i:ℤ) := by simp [twice]
  rw [←centre_iff h l (r:=fun i => (R0 i:ℤ)) y]
  exact forall_congr' fun _ => two_iff (same _) _

theorem exponential_cast (R0 : Budget) (i : ℕ) :
    (exponential R0 i:ℤ) = 2*(jump (R0 i)-1) := by
  have := positive (R0 i)
  unfold exponential
  rw [Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ jump (R0 i)-1)]
  norm_num

theorem three_length (h : respects B M) (l : respects B N) :
    test_at (Fin 3) B R0 M N ↔ same_decks B (exponential R0) M N := by
  rw [←centre_iff h l (r:=fun i => jump (R0 i)-1) (exponential_cast R0)]
  exact forall_congr' fun _ => three_iff (same _) _

theorem every_length (h : respects B M) (l : respects B N) :
    test_at ℕ B R0 M N ↔ same_decks B (exponential R0) M N := by
  rw [←centre_iff h l (r:=fun i => jump (R0 i)-1) (exponential_cast R0)]
  exact forall_congr' fun _ => unrestricted_iff (same _) _

end Return.Circles.Inspection

/- One and the same criterion for which cycles and rank budgets
   support every admissible assignment under fixed observations.
   The observations are all sentences of the given positive ranks. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}

def limited (r : Budget) := ∃ a, ∀ i, r i ≤ a

theorem doubles : limited (twice R0) ↔ limited R0 := by
  unfold limited twice
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,fun i => by have := h i;omega⟩
  rintro ⟨k,h⟩
  exact ⟨2*k,fun i => by have := h i;omega⟩

theorem rises : StrictMono jump := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := positive n
  rw [jump]
  omega

theorem covers (n : ℕ) : (n:ℤ)+1 ≤ jump n := by
  induction n with
  | zero => simp [jump]
  | succ n ih => rw [jump];omega

theorem powers : limited (exponential R0) ↔ limited R0 := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,fun i => by
      have := h i
      have := exponential_cast R0 i
      have := covers (R0 i)
      omega⟩
  rintro ⟨k,h⟩
  refine ⟨(2*jump k).toNat,fun i => ?_⟩
  have a := rises.monotone (h i)
  have b := exponential_cast R0 i
  have c := Int.toNat_of_nonneg (by have := positive k;omega : 0 ≤ 2*jump k)
  omega

def all_rules (I : Type) [DecidableEq I] (B R0 : Budget) :=
  ∃ M, respects B M ∧ primitive B M ∧ frequent M ∧
    ∀ L, Rules L → ∃ N, respects B N ∧ primitive B N ∧ frequent N ∧
      test_at I B R0 M N ∧ visible N = L

theorem transfer {I : Type} [DecidableEq I] {R : Budget} (h : ∀ i, 0 < B i)
    (e : ∀ {M N}, respects B M → respects B N → (test_at I B R0 M N ↔ same_decks B R M N))
    (w : limited R ↔ limited R0) :
    all_rules I B R0 ↔ grows B ∧ limited R0 := by
  rw [←w,limited,←decks_iff h]
  constructor
  · rintro ⟨M,p,d,f,y⟩
    refine ⟨M,p,d,f,fun L u => ?_⟩
    obtain ⟨N,l,q,m,k,v⟩ := y _ u
    exact ⟨N,l,q,m,(e p l).mp k,v⟩
  rintro ⟨M,p,d,f,y⟩
  refine ⟨M,p,d,f,fun L u => ?_⟩
  obtain ⟨N,l,q,m,k,v⟩ := y _ u
  exact ⟨N,l,q,m,(e p l).mpr k,v⟩

theorem with_two (h : ∀ i, 0 < B i) :
    all_rules (Fin 2) B R0 ↔ grows B ∧ limited R0 :=
  transfer h two_length doubles

theorem with_three (h : ∀ i, 0 < B i) :
    all_rules (Fin 3) B R0 ↔ grows B ∧ limited R0 :=
  transfer h three_length powers

theorem with_counting (h : ∀ i, 0 < B i) :
    all_rules ℕ B R0 ↔ grows B ∧ limited R0 :=
  transfer h every_length powers

end Return.Circles.Inspection

/- One variable with relational successor records only the
   number of places bearing each letter. Every self edge has
   the same truth value, and a new count rebinds the sole name. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}
variable {I : Type} [DecidableEq I] {V W : Set I} {σ τ : I → X}
variable {W0 : Set (Fin 2)} {σ' τ' : Fin 2 → X}

theorem unary [Finite X] (s : samePeriod S) (l : matched S f g 0)
    (φ : Test (Fin 1)) {V : Set (Fin 1)} (a : within φ V)
    {σ τ : Fin 1 → X} (h : ∀ i ∈ V, f (σ i) = g (τ i)) :
    holds S f φ σ ↔ holds S g φ τ := by
  induction φ generalizing V σ τ with
  | yes => exact Iff.rfl
  | colour i j => rw [holds,holds,h i a]
  | eq i j => rw [Subsingleton.elim i j];simp [holds]
  | next i j => rw [Subsingleton.elim i j];exact s _ _ _
  | neg _ ih => exact not_congr (ih a h)
  | both _ _ ih iy => exact and_congr (ih a.1 h) (iy a.2 h)
  | count i k t ih =>
    obtain ⟨p,v⟩ := l
    have c : Nat.card {x : X // holds S f t (update σ i x)} =
        Nat.card {x : X // holds S g t (update τ i x)} := by
      apply equal_number _ _ p
      intro x
      refine ih a (fun j _ => ?_)
      have y := v x 0 (by unfold close;omega)
      rw [S.zero,S.zero] at y
      rw [Subsingleton.elim j i,update_same,update_same]
      exact y
    exact Iff.of_eq (congrArg (fun m => m=k) c)

theorem one_iff [Finite X] (s : samePeriod S) (n : ℕ) :
    equivalent (Fin 1) S f g (n+1) ↔ matched S f g 0 :=
  ⟨fun e => counts_imply (zero_spots (Fin 1)) 0
    (fun φ a l => e φ a (by omega)),
  fun p φ a _ _ _ => unary s p φ a (fun _ v => v.elim)⟩

theorem one_length (h : respects B M) (l : respects B N) :
    test_at (Fin 1) B R0 M N ↔ same_decks B (fun _ => 0) M N := by
  rw [←centre_iff h l (r:=fun _ => 0) (by simp)]
  exact forall_congr' fun _ => one_iff (same _) _

theorem with_one (h : ∀ i, 0 < B i) :
    all_rules (Fin 1) B R0 ↔ grows B := by
  have e : all_rules (Fin 1) B R0 ↔ all_rules (Fin 2) B (fun _ => 0) := by
    have v : ∀ {M N}, respects B M → respects B N →
        (test_at (Fin 1) B R0 M N ↔ test_at (Fin 2) B (fun _ => 0) M N) :=
      fun p q => (one_length p q).trans (by simpa [twice] using
        (two_length (R0:=fun _ => 0) p q).symm)
    unfold all_rules
    apply exists_congr
    intro M
    refine and_congr_right fun p => and_congr_right fun _ => and_congr_right fun _ => ?_
    apply forall_congr'
    intro L
    apply forall_congr'
    intro _
    refine exists_congr fun N => and_congr_right fun q => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr (v p q) Iff.rfl
  rw [e,with_two h]
  exact and_iff_left ⟨0,fun _ => le_rfl⟩

end Return.Circles.Inspection

/- One rank-one schema suffices when terms of arbitrary size
   are allowed. A sentence specifies the labels found at a
   finite list of forward iterates of a single variable. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}

def trace (M : Script) (i m : ℕ) (w : Fin m → ℕ) :=
  ∃ t : ℤ, ∀ z : Fin m, M i (t+z.val) = w z

def rotated (M N : Script) :=
  ∀ i, ∃ t, ∀ u, M i u = N i (t+u)

theorem functional (h : ∀ i, 0 < B i) (a : respects B M) (b : respects B N)
    (l : ∀ i m w, trace M i m w → trace N i m w) : rotated M N := by
  intro i
  obtain ⟨t,e⟩ := l i (B i) (fun z => M i z.val) ⟨0,fun _ => by simp⟩
  refine ⟨t,fun u => ?_⟩
  have p : 0 < (B i:ℤ) := by have := h i;omega
  have c := Int.emod_nonneg u p.ne'
  have d := Int.emod_lt_of_pos u p
  have v := Int.toNat_of_nonneg c
  have r := e ⟨(u%(B i:ℤ)).toNat,by omega⟩
  simp only [v,cycle_entry a] at r
  rw [←r,←cycle_entry b i (t+u),←cycle_entry b i (t+u%(B i:ℤ)),Int.add_emod_emod]

theorem read_rotated (h : rotated M N) : ∀ {U Q}, visible M U Q → visible N U Q := by
  intro U Q a
  obtain ⟨F,r,k,V,f,l,w⟩ := table_iff.mpr a
  refine table_iff.mp ⟨F,r,k,V,f,l,fun i p t => ?_⟩
  obtain ⟨d,e⟩ := h i
  have v : reading N F r i t = reading M F r i (t-d) := by
    funext z
    unfold reading
    rw [e,show d+(t-d+z.val.1)=t+z.val.1 by omega]
  rw [v,w _ p]

theorem preserves (h : rotated M N) : visible M = visible N := by
  have inv : rotated N M := by
    intro i
    obtain ⟨d,e⟩ := h i
    exact ⟨-d,fun t => by rw [e,show d+(-d+t)=t by omega]⟩
  exact funext fun _ => funext fun _ => propext ⟨read_rotated h,read_rotated inv⟩

theorem all_walks (h : ∀ i, 0 < B i) (a : respects B M) (b : respects B N)
    (l : ∀ i m w, trace M i m w → trace N i m w) : visible M = visible N :=
  preserves (functional h a b l)

end Return.Circles.Inspection

/- A stronger obstruction to simultaneous variation. If every
   *fixed* finite local observation possible on N is eventually
   possible on M, every fact M can read is also readable on N.
   The cutoff can depend on the test. No equality of counts,
   simultaneous choice of rank, or periodicity is needed. -/
open Set Function
namespace Return.Circles.Inspection
open Track Rates Ordering
variable {b i j k r m n : ℕ} {p t u v d z a w : ℤ}
variable {M N : Script} {B R0 : Budget}
variable {L : Menu} {P Q : Fact}
variable {X : Type} {S : Motion X} {f g : X → ℕ} {A : Set (X × X)}
variable {x y w1 w2 : X} {e : X × X}
variable {F U : Set ℕ}

def possible (M : Script) {F : Set ℕ} {r : ℕ} (w : Picture F r) (i : ℕ) :=
  ∃ t, reading M F r i t = w

def covered (M N : Script) (U : Set ℕ) :=
  ∀ (F : Set ℕ), F.Finite → F ⊆ U → ∀ r (w : Picture F r), ∃ k, ∀ i > k,
    possible N w i → possible M w i

theorem all_outcomes (e : covered M N U) (y : F.Finite) (l : F ⊆ U) (r : ℕ) :
    ∃ k, ∀ i > k, ∀ t, ∃ u, reading M F r i u = reading N F r i t := by
  letI : Finite (window F r) := (finite_window y r).to_subtype
  choose b h using e F y l r
  obtain ⟨k,a⟩ := (finite_range b).bddAbove
  exact ⟨k,fun i p t => h (reading N F r i t) i
    (lt_of_le_of_lt (a (mem_range_self _)) p) ⟨t,rfl⟩⟩

theorem preserves_answers (e : covered M N U) : Incl (visible M U) (visible N U) := by
  intro Q p
  obtain ⟨F,r,k,V,f,l,w⟩ := table_iff.mpr p
  obtain ⟨b,y⟩ := all_outcomes e f l r
  refine table_iff.mp ⟨F,r,max k b,V,f,l,fun i q t => ?_⟩
  obtain ⟨u,z⟩ := y i (by omega) t
  rw [←z,w _ (by omega)]

theorem all_observers (e : covered M N univ) (p : covered N M univ) :
    visible M = visible N := by
  funext U Q
  exact propext ⟨preserves_answers (U:=U) (fun F c _ => e F c (subset_univ _)) Q,
    preserves_answers (U:=U) (fun F c _ => p F c (subset_univ _)) Q⟩

end Return.Circles.Inspection

#print axioms Return.Circles.Inspection.one_step
#print axioms Return.Circles.Inspection.take_one
#print axioms Return.Circles.Inspection.linear
#print axioms Return.Circles.Inspection.keep_one
#print axioms Return.Circles.Inspection.keep_names
#print axioms Return.Circles.Inspection.rebinding
#print axioms Return.Circles.Inspection.two_agree
#print axioms Return.Circles.Inspection.two_iff
#print axioms Return.Circles.Inspection.centre
#print axioms Return.Circles.Inspection.centre_iff
#print axioms Return.Circles.Inspection.two_length
#print axioms Return.Circles.Inspection.exponential_cast
#print axioms Return.Circles.Inspection.three_length
#print axioms Return.Circles.Inspection.every_length
#print axioms Return.Circles.Inspection.doubles
#print axioms Return.Circles.Inspection.rises
#print axioms Return.Circles.Inspection.covers
#print axioms Return.Circles.Inspection.powers
#print axioms Return.Circles.Inspection.transfer
#print axioms Return.Circles.Inspection.with_two
#print axioms Return.Circles.Inspection.with_three
#print axioms Return.Circles.Inspection.with_counting
#print axioms Return.Circles.Inspection.unary
#print axioms Return.Circles.Inspection.one_iff
#print axioms Return.Circles.Inspection.one_length
#print axioms Return.Circles.Inspection.with_one
#print axioms Return.Circles.Inspection.functional
#print axioms Return.Circles.Inspection.read_rotated
#print axioms Return.Circles.Inspection.preserves
#print axioms Return.Circles.Inspection.all_walks
#print axioms Return.Circles.Inspection.all_outcomes
#print axioms Return.Circles.Inspection.preserves_answers
#print axioms Return.Circles.Inspection.all_observers
