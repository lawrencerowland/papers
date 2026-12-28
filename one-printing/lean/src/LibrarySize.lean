import Adjacency

/- A diagonal fact. For each proposed reference, finite reader,
   answer table and cutoff, wait for one wheel on which the
   predicted answer must be correct, and give the other answer.
   Computation at a fixed index requires only a finite scan. -/
open Set Function
namespace Return.Circles.Exchange
open Track Rates Ordering
variable {i j k n r m b : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N L0 : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}

abbrev Job := ℕ × Finset ℕ × ℕ × ℕ × Choices

def jobAt (n : ℕ) := (Denumerable.eqv Job).symm n

def due (B C R0 : Budget) (i n : ℕ) :=
  let r := (jobAt n).2.2.1
  (jobAt n).2.2.2.1 < i ∧
    (2*r ≤ R0 i ∨ (4*C i+1)*(2*r+1) ≤ B i)

instance dueDec (B C R0 : Budget) (i n : ℕ) : Decidable (due B C R0 i n) := by
  unfold due
  dsimp only
  infer_instance

def cursor (B C R0 : Budget) : ℕ → ℕ
  | 0 => 0
  | i+1 => let n := cursor B C R0 i; if due B C R0 i n then n+1 else n

def failure (B C R0 : Budget) :=
  ∀ k r, ∃ i > k, 2*r ≤ R0 i ∨ (4*C i+1)*(2*r+1) ≤ B i

theorem eventually (h : failure B C R0) (i n : ℕ) :
    ∃ j ≥ i, due B C R0 j n := by
  obtain ⟨j,c,d⟩ := h (max i (jobAt n).2.2.2.1) (jobAt n).2.2.1
  exact ⟨j,by omega,by exact ⟨by omega,d⟩⟩

theorem handled (h : failure B C R0) (n : ℕ) :
    ∃ i, cursor B C R0 i = n ∧ due B C R0 i n := by
  induction n with
  | zero =>
    have e := eventually h 0 0
    let t := Nat.find e
    refine ⟨t,?_,(Nat.find_spec e).2⟩
    have l : ∀ i ≤ t, cursor B C R0 i = 0 := by
      intro i p
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [cursor]
        dsimp only
        rw [ih (by omega),if_neg (fun a => Nat.find_min e (by omega : i < t) ⟨zero_le _,a⟩)]
    exact l _ le_rfl
  | succ n ih =>
    obtain ⟨i,p,u⟩ := ih
    have e := eventually h (i+1) (n+1)
    let t := Nat.find e
    refine ⟨t,?_,(Nat.find_spec e).2⟩
    have b : i+1 ≤ t := (Nat.find_spec e).1
    have l : ∀ j, i+1 ≤ j → j ≤ t → cursor B C R0 j = n+1 := by
      intro j a z
      induction j with
      | zero => omega
      | succ j ih =>
        rw [cursor]
        dsimp only
        rcases (Nat.le_of_succ_le_succ a).eq_or_lt with rfl|a0
        · rw [p,if_pos u]
        rw [ih a0 (by omega),if_neg (fun a => Nat.find_min e (by omega : j < t) ⟨a0,a⟩)]
    exact l _ b le_rfl

def predict (B C R0 : Budget) (A : ℕ → Script) (i : ℕ) : Job → Bool
  | (k,f,r,_,W) =>
    if 2*r ≤ R0 i then decide (copy (A k) f r i r ∈ W)
    else decide (yesTest (B i) (C i) (A k) f r i W)

def refuse (B C R0 : Budget) (A : ℕ → Script) (i : ℕ) : Bool :=
  !predict B C R0 A i (jobAt (cursor B C R0 i))

end Return.Circles.Exchange

/- No choice of a reference from a countable list, a method
   of moving intact pieces, or a group of observers can give
   the diagonal answer uniformly. No effectivity assumptions
   on the choice or the observer group are needed. -/
open Set Function
namespace Return.Circles.Exchange
open Track Rates Ordering
variable {i j k n r m b : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N L0 : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}
variable {A : ℕ → Script} {W : Choices} {f : Finset ℕ}

def follows (B C R0 : Budget) (M N : Script) :=
  sees_start R0 M N ∧ ∀ i, retains (B i) (C i) (M i) (N i)

theorem forecast (p : follows B C R0 (A k) N)
    (h : 2*r ≤ R0 i ∨ (4*C i+1)*(2*r+1) ≤ B i)
    (a : ∀ t, copy N f r i t ∈ W ↔ Q i) :
    predict B C R0 A i (k,f,r,m,W) = true ↔ Q i := by
  by_cases l : 2*r ≤ R0 i
  · simp only [predict,if_pos l]
    obtain ⟨t,e⟩ := read_from_start p.1 l (↑f : Set ℕ)
    rw [decide_eq_true_eq,←copy_eq,e,copy_eq,a]
  simp only [predict,if_neg l]
  rw [decide_eq_true_eq]
  exact reflects (p.2 i) (h.resolve_left l) a

theorem missing (h : failure B C R0) (p : follows B C R0 (A k) N) :
    ¬visible N U (fun i => refuse B C R0 A i = true) := by
  intro c
  obtain ⟨F,r,m,V,y,_,a⟩ := table_iff.mpr c
  obtain ⟨f,l⟩ : ∃ f : Finset ℕ, (↑f : Set ℕ) = F := ⟨_,y.coe_toFinset⟩
  subst F
  obtain ⟨W,d⟩ := list_all V
  let n := Denumerable.eqv Job (k,f,r,m,W)
  have j : jobAt n = (k,f,r,m,W) := Equiv.symm_apply_apply _ _
  obtain ⟨i,b,e⟩ := handled h n
  simp only [due,j] at e
  have z : ∀ t, copy N f r i t ∈ W ↔ refuse B C R0 A i = true := by
    intro t
    rw [←copy_eq,d]
    exact a _ e.1 _
  have w := forecast (Q:=fun i => refuse B C R0 A i = true) (m:=m) p e.2 z
  simp only [refuse,b,j] at w
  cases v : predict B C R0 A i (k,f,r,m,W) <;> simp [v] at w

def library (B C R0 : Budget) :=
  ∃ A : ℕ → Script, ∀ M, ∃ k N, respects B N ∧ follows B C R0 (A k) N ∧
    visible N {0} = visible M {0}

theorem cannot (p : library B C R0) : ¬failure B C R0 := by
  obtain ⟨A,a⟩ := p
  obtain ⟨M,b⟩ := any_request (fun i => refuse B C R0 A i = true)
  obtain ⟨k,N,_,h,e⟩ := a M
  exact fun v => missing (U:={0}) v h (by rwa [e])

end Return.Circles.Exchange

/- The minimum asymptotic rate of permitted edits is linear.
   Any positive lower bound on the fraction, however small,
   suffices with a single reference and disjoint adjacent pairs. -/
open Set Function
namespace Return.Circles.Exchange
open Track Rates Ordering
variable {i j k n r m b : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N L0 : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}

def positive_share (B C : Budget) := ∃ d k, ∀ i > k, B i ≤ d*C i

def conditions (B C R0 : Budget) :=
  grows B ∧ (∃ a, ∀ i, R0 i ≤ a) ∧ positive_share B C

theorem small_share (a : grows B) (p : ¬positive_share B C) : failure B C R0 := by
  intro k r
  let v := 2*r+1
  obtain ⟨b,t⟩ := a v
  unfold positive_share at p
  push_neg at p
  obtain ⟨i,l,h⟩ := p (v*5) (max b k)
  have e : v ≤ B i := by have := t i (by omega);omega
  refine ⟨i,by omega,Or.inr ?_⟩
  rw [mul_comm]
  change v*(4*C i+1) ≤ _
  by_cases z : C i = 0
  · simpa [z] using e
  rw [mul_assoc] at h
  exact (Nat.mul_le_mul_left v (by omega : 4*C i+1 ≤ 5*C i)).trans h.le

theorem requires_all (d : ∀ i, 0 < B i) (p : library B C R0) :
    conditions B C R0 := by
  have b : from_library B R0 := by
    obtain ⟨A,w⟩ := p
    refine ⟨A,fun M => ?_⟩
    obtain ⟨k,N,l,e,c⟩ := w M
    exact ⟨k,N,l,e.1,c⟩
  obtain ⟨h,t⟩ := two_limits d b
  exact ⟨h,t,by_contra (fun y => cannot p (small_share h y))⟩

theorem choose_width (p : positive_share B C) (a : ℕ) :
    ∃ q : ℤ, a+7 ≤ q ∧ ∀ i, (B i:ℤ) < q ∨ (B i:ℤ) ≤ q*C i := by
  obtain ⟨d,k,h⟩ := p
  obtain ⟨m,v⟩ := ((finite_le_nat k).image B).bddAbove
  let q := a+7+d+m
  refine ⟨q,by dsimp [q];omega,fun i => ?_⟩
  by_cases l : i ≤ k
  · have := v (mem_image_of_mem B (show i ∈ {i | i ≤ k} from l))
    exact Or.inl (by dsimp [q];omega)
  have y := (h i (by omega)).trans (Nat.mul_le_mul_right (C i) (show d ≤ q by dsimp [q];omega))
  right
  exact_mod_cast y

def available (B C R0 : Budget) :=
  ∃ (M : Script) (S : ℕ → Finset ℤ), respects B M ∧ primitive B M ∧ frequent M ∧
    (∀ i, proper (B i) (S i) ∧ (S i).card ≤ C i) ∧
    ∀ L, Rules L → ∃ N, respects B N ∧ primitive B N ∧ frequent N ∧
      (∀ i, swapped (B i) (S i) (M i) (N i)) ∧ same_decks B R0 M N ∧ visible N = L

theorem enough (h : conditions B C R0) : available B C R0 := by
  obtain ⟨a,⟨m,v⟩,e⟩ := h
  obtain ⟨q,l,u⟩ := choose_width e m
  have g : 7 ≤ q := by omega
  let D : Data := fun _ _ => false
  refine ⟨write q B D,fun i => pairs q (B i),periodic _ _ _,shortest g _ _,letters_late g a D,
    fun i => ⟨disjoint g _,fits_budget g (u i)⟩,fun L y => ?_⟩
  obtain ⟨E,w⟩ := can_list y
  refine ⟨write q B E,periodic _ _ _,shortest g _ _,letters_late g a E,
    moves_one g _ _ _,fun i => ?_,?_⟩
  · obtain ⟨t,p⟩ := equal_counts g B D E i
    exact ⟨t,fun x z b c => p x z b (by have := v i;omega)⟩
  exact funext fun U => funext fun Q => propext ((answers g a ..).trans (exactly_listed y w))

theorem weaken (d : ∀ i, 0 < B i) (p : available B C R0) : library B C R0 := by
  obtain ⟨M,S,_,_,_,g,h⟩ := p
  refine ⟨fun _ => M,fun W => ?_⟩
  obtain ⟨N,l,_,_,e,b,v⟩ := h _ (necessary W)
  exact ⟨0,N,l,⟨prefix_present d b,fun i => spares (e i) (g i).2⟩,congrFun v _⟩

theorem swaps_iff (d : ∀ i, 0 < B i) : available B C R0 ↔ conditions B C R0 :=
  ⟨fun v => requires_all d (weaken d v),enough⟩

theorem library_exact (d : ∀ i, 0 < B i) : library B C R0 ↔ available B C R0 :=
  ⟨fun v => enough (requires_all d v),weaken d⟩

end Return.Circles.Exchange

/- On a common subsequence, every readable fact from any
   qualifying rearrangement is eventually predicted by its
   reference and its own finite table. -/
open Set Function
namespace Return.Circles.Exchange
open Track Rates Ordering
variable {i j k n r m b : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N L0 : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}

def selected (B C R0 : Budget) (d : ℕ → ℕ) :=
  ∀ i, 2*i ≤ R0 (d i) ∨ (4*C (d i)+1)*(2*i+1) ≤ B (d i)

theorem choose_rows (h : failure B C R0) : ∃ d, StrictMono d ∧ selected B C R0 d := by
  choose f a p using h
  let d : ℕ → ℕ := Nat.rec (f 0 0) (fun n j => f j (n+1))
  refine ⟨d,strictMono_nat_of_lt_succ (fun n => a (d n) (n+1)),fun i => ?_⟩
  cases i with
  | zero => exact p 0 0
  | succ n => exact p (d n) (n+1)

def result (B C R0 : Budget) (M : Script) (d : ℕ → ℕ) : Record → Fact
  | (f,r,k,I,W),i => if i ≤ k then i ∈ I else
    predict B C R0 (fun _ => M) (d i) (0,f,r,k,W) = true

theorem prediction {d : ℕ → ℕ} (l : StrictMono d) (h : selected B C R0 d)
    (p : follows B C R0 M N) (w : visible N U Q) :
    Q ∘ d ∈ range (result B C R0 M d) := by
  classical
  obtain ⟨F,r,k,V,y,_,a⟩ := table_iff.mpr w
  obtain ⟨f,v⟩ : ∃ f : Finset ℕ, (↑f : Set ℕ) = F := ⟨_,y.coe_toFinset⟩
  subst F
  obtain ⟨W,e⟩ := list_all V
  let b := max k r
  refine ⟨(f,r,b,(Finset.range (b+1)).filter (Q ∘ d),W),funext fun i => propext ?_⟩
  by_cases u : i ≤ b
  · simp [result,u,Nat.lt_succ_iff]
  have z := l.id_le i
  have ok : ∀ t, copy N f r (d i) t ∈ W ↔ Q (d i) := by
    intro t
    rw [←copy_eq,e]
    exact a _ (by dsimp [b] at u;omega) _
  simp only [result,if_neg u,comp_apply]
  apply forecast (A:=fun _ => M) p _ ok
  dsimp [b] at u
  rcases h i with m|m
  · exact Or.inl (by omega)
  exact Or.inr ((Nat.mul_le_mul_left _ (by omega : 2*r+1 ≤ 2*i+1)).trans m)

theorem countable_per_reference (h : failure B C R0) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ M : Script,
      {Y | ∃ N U Q, follows B C R0 M N ∧ visible N U Q ∧ Q ∘ d = Y}.Countable := by
  obtain ⟨d,a,l⟩ := choose_rows h
  refine ⟨d,a,fun M => (countable_range (result B C R0 M d)).mono ?_⟩
  rintro _ ⟨N,U,Q,p,w,rfl⟩
  exact prediction a l p w

end Return.Circles.Exchange

/- One template or continuum many. In the lower bound the
   template need not be periodic or primitive and the reader
   may be chosen after the question is specified. -/
open Set Function
namespace Return.Circles.Exchange
open Track Rates Ordering
variable {i j k n r m b : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N L0 : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}
open Cardinal
open scoped Cardinal
variable {J : Type}

def supplies (J : Type) (B C R0 : Budget) :=
  ∃ A : J → Script, ∀ M, ∃ k N, respects B N ∧ follows B C R0 (A k) N ∧
    visible N {0} = visible M {0}

def each_fact (J : Type) (B C R0 : Budget) :=
  ∃ A : J → Script, ∀ Q : Fact, ∃ k N U, follows B C R0 (A k) N ∧ visible N U Q

theorem supplies_one (h : supplies J B C R0) : each_fact J B C R0 := by
  obtain ⟨A,a⟩ := h
  refine ⟨A,fun Q => ?_⟩
  obtain ⟨M,v⟩ := any_request Q
  obtain ⟨k,N,_,w,m⟩ := a M
  exact ⟨k,N,{0},w,by rwa [m]⟩

theorem requires_continuum [Nonempty J] (h : failure B C R0) (p : each_fact J B C R0) :
    𝔠 ≤ #J := by
  obtain ⟨d,a,l⟩ := choose_rows h
  obtain ⟨A,w⟩ := p
  let f : J × Record → Fact := fun x => result B C R0 (A x.1) d x.2
  have z : Surjective f := by
    intro P
    obtain ⟨Q,e⟩ := a.injective.surjective_comp_right (γ:=Prop) P
    obtain ⟨k,N,U,t,y⟩ := w Q
    obtain ⟨r,v⟩ := prediction a l t y
    exact ⟨(k,r),v.trans e⟩
  have b := Cardinal.mk_le_of_surjective z
  have c : #Fact = 𝔠 := by
    change #(Set ℕ) = _
    rw [Cardinal.mk_set,Cardinal.mk_nat,Cardinal.two_power_aleph0]
  have o : #Record = ℵ₀ := Cardinal.mk_eq_aleph0 _
  rw [c,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,o,
      Cardinal.mul_eq_max_of_aleph0_le_right (Cardinal.mk_ne_zero _) le_rfl] at b
  exact (le_max_iff.mp b).resolve_right Cardinal.aleph0_lt_continuum.not_le

def designs (J : Type) (B C R0 : Budget) :=
  ∃ (A : J → Script) (S : ℕ → Finset ℤ),
    (∀ j, respects B (A j) ∧ primitive B (A j) ∧ frequent (A j)) ∧
    (∀ i, proper (B i) (S i) ∧ (S i).card ≤ C i) ∧
    ∀ L, Rules L → ∃ j N, respects B N ∧ primitive B N ∧ frequent N ∧
      (∀ i, swapped (B i) (S i) (A j i) (N i)) ∧ same_decks B R0 (A j) N ∧ visible N = L

theorem weaken_designs (d : ∀ i, 0 < B i) (p : designs J B C R0) :
    supplies J B C R0 := by
  obtain ⟨A,S,_,g,h⟩ := p
  refine ⟨A,fun W => ?_⟩
  obtain ⟨j,N,l,_,_,e,b,v⟩ := h _ (necessary W)
  exact ⟨j,N,l,⟨prefix_present d b,fun i => spares (e i) (g i).2⟩,congrFun v _⟩

theorem weak_bound [Nonempty J] (d : ∀ i, 0 < B i) (p : supplies J B C R0) :
    grows B ∧ (conditions B C R0 ∨ 𝔠 ≤ #J) := by
  have g : grows B := by
    apply (universal_iff d).mp
    apply (one_lamp_iff d).mpr
    obtain ⟨A,a⟩ := p
    intro M
    obtain ⟨_,N,w,_,l⟩ := a M
    exact ⟨N,w,l⟩
  refine ⟨g,or_iff_not_imp_right.mpr fun e => ?_⟩
  have n : ¬failure B C R0 := fun h => e (requires_continuum h (supplies_one p))
  refine ⟨g,by_contra fun h => n ?_,by_contra fun v => n (small_share g v)⟩
  push_neg at h
  intro k r
  obtain ⟨i,a,w⟩ := later_big h (k+1) (2*r)
  exact ⟨i,a,Or.inl w.le⟩

end Return.Circles.Exchange

/- The continuum upper bound simply budgets one template
   per script, normalised so all of them are primitive and
   every colour occurs with bounded gaps on late cycles. -/
open Set Function
namespace Return.Circles.Exchange
open Track Rates Ordering
variable {i j k n r m b : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N L0 : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}
open Cardinal
open scoped Cardinal
variable {J : Type}

theorem abundant (h : grows B) (y : 𝔠 ≤ #J) : designs J B C R0 := by
  have v : #Script = 𝔠 := by
    unfold Script
    simp only [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.mk_int,Cardinal.mk_nat,
      Cardinal.aleph0_power_aleph0,Cardinal.continuum_power_aleph0]
  have e : #Script ≤ #J := v.le.trans y
  obtain ⟨w⟩ : Nonempty (Script ↪ J) := e
  let A := fun j => repack 0 B (invFun w j)
  have a : ∀ j, respects B (A j) ∧ primitive B (A j) ∧ frequent (A j) :=
    fun _ => ⟨periodic _ _ _,shortest (by simp) _ _,letters_late (by simp) h _⟩
  refine ⟨A,fun _ => ∅,a,fun i => by simp [proper],fun L u => ?_⟩
  obtain ⟨M,_,l⟩ := (characterisation h).mpr u
  refine ⟨w M,A (w M),(a _).1,(a _).2.1,(a _).2.2,
    fun _ => by simp [swapped],fun _ => ⟨Equiv.refl _,fun _ _ _ _ => rfl⟩,?_⟩
  dsimp only [A]
  rw [leftInverse_invFun w.injective M,same_facts h,l]

theorem complete_iff [Nonempty J] (d : ∀ i, 0 < B i) :
    designs J B C R0 ↔ grows B ∧ (conditions B C R0 ∨ 𝔠 ≤ #J) := by
  refine ⟨fun p => weak_bound d (weaken_designs d p),?_⟩
  rintro ⟨h,u|u⟩
  · obtain ⟨M,S,p,q,r,l,t⟩ := enough u
    obtain ⟨j⟩ := ‹Nonempty J›
    exact ⟨fun _ => M,S,fun _ => ⟨p,q,r⟩,l,fun L v => ⟨j,t L v⟩⟩
  exact abundant h u

theorem indistinguishable_prices [Nonempty J] (d : ∀ i, 0 < B i) :
    supplies J B C R0 ↔ designs J B C R0 :=
  ⟨fun p => (complete_iff d).mpr (weak_bound d p),weaken_designs d⟩

end Return.Circles.Exchange

#print axioms Return.Circles.Exchange.eventually
#print axioms Return.Circles.Exchange.handled
#print axioms Return.Circles.Exchange.forecast
#print axioms Return.Circles.Exchange.missing
#print axioms Return.Circles.Exchange.cannot
#print axioms Return.Circles.Exchange.small_share
#print axioms Return.Circles.Exchange.requires_all
#print axioms Return.Circles.Exchange.choose_width
#print axioms Return.Circles.Exchange.enough
#print axioms Return.Circles.Exchange.weaken
#print axioms Return.Circles.Exchange.swaps_iff
#print axioms Return.Circles.Exchange.library_exact
#print axioms Return.Circles.Exchange.choose_rows
#print axioms Return.Circles.Exchange.prediction
#print axioms Return.Circles.Exchange.countable_per_reference
#print axioms Return.Circles.Exchange.supplies_one
#print axioms Return.Circles.Exchange.requires_continuum
#print axioms Return.Circles.Exchange.weaken_designs
#print axioms Return.Circles.Exchange.weak_bound
#print axioms Return.Circles.Exchange.abundant
#print axioms Return.Circles.Exchange.complete_iff
#print axioms Return.Circles.Exchange.indistinguishable_prices
