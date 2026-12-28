import Decoding

/- A fixed lamp on a cycle of bounded length has only finitely
   many possible traces, even if the observer can ask about any
   finite list of offsets and agree on the origin in advance. -/
open Set Function
namespace Return.Circles
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

def stamp (M : Script) (B : Budget) (b i : ℕ) : Fin (b+1) × (Fin b → Prop) :=
  (⟨B i%(b+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,fun j => 0 = M i j.val)

theorem cycle_entry (p : respects B M) (i : ℕ) (t : ℤ) :
    M i (t%(B i:ℤ)) = M i t := by
  have l := (p i).int_mul (t / (B i:ℤ)) (t % (B i:ℤ))
  simp only [Int.cast_id] at l
  rw [mul_comm,Int.emod_add_ediv] at l
  exact l.symm

theorem same_stamp (p : respects B M) (d : ∀ i, 0 < B i) (a : B i ≤ b)
    (c : B j ≤ b) (e : stamp M B b i = stamp M B b j) (t : ℤ) :
    (0 = M i t ↔ 0 = M j t) := by
  have v : B i = B j := by
    have y := congrArg (fun x => x.1.val) e
    simpa only [stamp,Nat.mod_eq_of_lt (Nat.lt_succ_of_le a),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le c)] using y
  rw [←cycle_entry p i t,←cycle_entry p j t,←v]
  have w : 0 < (B i:ℤ) := by exact_mod_cast d i
  have h := Int.emod_nonneg t w.ne'
  have z := Int.emod_lt_of_pos t w
  have ht := Int.toNat_of_nonneg h
  have q := Iff.of_eq (congrFun (congrArg Prod.snd e)
    (⟨(t%(B i:ℤ)).toNat,by omega⟩ : Fin b))
  simpa only [stamp,Int.toNat_of_nonneg h] using q

theorem short_read (p : respects B M) (d : ∀ i, 0 < B i) (a : B i ≤ b)
    (c : B j ≤ b) (e : stamp M B b i = stamp M B b j) (l : F ⊆ {0}) (r : ℕ) :
    reading M F r i 0 = reading M F r j 0 := by
  funext v
  have z : v.val.2 = 0 := l v.property.2
  unfold reading;rw [z];exact propext (same_stamp p d a c e _)

theorem frequent_value {J : Type} [Finite J] (f : ℕ → J) :
    ∃ y, ∀ k, ∃ n > k, f n = y := by
  classical
  by_contra h
  push_neg at h
  choose b a using h
  obtain ⟨m,d⟩ := (finite_range b).bddAbove
  exact a (f (m+1)) (m+1) (Nat.lt_succ_of_le (d (mem_range_self _))) rfl

theorem short_list (q : ¬grows B) :
    ∃ (b : ℕ) (s : ℕ → ℕ), StrictMono s ∧ ∀ j, B (s j) ≤ b := by
  unfold grows at q
  push_neg at q
  obtain ⟨b,h⟩ := q
  choose f y z using h
  let s : ℕ → ℕ := Nat.rec (f 0) (fun _ i => f i)
  refine ⟨b.toNat,s,strictMono_nat_of_lt_succ (fun n => y (s n)),?_⟩
  have a := z 0
  have u := Int.toNat_of_nonneg (by omega : 0 ≤ b)
  intro j
  cases j with
  | zero => have := z 0;change B (f 0) ≤ b.toNat;omega
  | succ j => have := z (s j);change B (f (s j)) ≤ b.toNat;omega

end Return.Circles

/- If there are infinitely many short cycles one can demand that
   a single observer recognise countably many disjoint infinite
   classes among them. Finitely many traces cannot do this.
   The demand itself satisfies every rule. -/
open Set Function
namespace Return.Circles
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {s : ℕ → ℕ}

def piece (s : ℕ → ℕ) (n : ℕ) : Fact := fun i => ∃ z, i = s (Nat.pair n z)

theorem not_separated (p : respects B M) (d : ∀ i, 0 < B i) (a : StrictMono s)
    (c : ∀ j, B (s j) ≤ b) : ¬∀ n, visible M {0} (piece s n) := by
  intro h
  choose Y y using fun n => frequent_value (fun z => stamp M B b (s (Nat.pair n z)))
  obtain ⟨n,m,l,e⟩ := Finite.exists_ne_map_eq_of_infinite Y
  obtain ⟨F,r,k,_,q,v⟩ := h n
  obtain ⟨u,x,g⟩ := y n k
  obtain ⟨w,t,z⟩ := y m k
  have E := g.trans (e.trans z.symm)
  have y1 := (x.trans_le (Nat.right_le_pair n u)).trans_le (a.id_le _)
  have y2 := (t.trans_le (Nat.right_le_pair m w)).trans_le (a.id_le _)
  have A := v _ y1 _ y2 _ _ (short_read p d (c _) (c _) E q r)
  obtain ⟨j,b'⟩ := A.mp ⟨u,rfl⟩
  exact l (Nat.pair_eq_pair.mp (a.injective b')).1.symm

open scoped Classical

noncomputable def request (s : ℕ → ℕ) : Data := fun n i => decide (piece s (challenge n) i)

def standard : Budget := fun i => i+1

theorem grows_standard : grows standard := by
  intro z
  refine ⟨z.toNat,fun i t => ?_⟩
  unfold standard
  by_cases h : 0 ≤ z
  · have := Int.toNat_of_nonneg h;omega
  omega

theorem asks_every_piece (s : ℕ → ℕ) (n : ℕ) :
    visible (Ordering.write 7 standard (request s)) {0} (piece s n) := by
  let k := Nat.pair (name {0}) n
  have a : access {0} k := by simp [access,k,subject]
  have w : bit (request s) k = piece s n := by
    funext i;simp [bit,request,challenge,k]
  rw [←w]
  exact Ordering.readable (by decide : (7:ℤ) ≤ 7) grows_standard _ a

theorem characterisation (g : grows B) :
    (∃ M, respects B M ∧ visible M = L) ↔ Rules L := by
  constructor
  · rintro ⟨M,_,rfl⟩
    exact necessary _
  intro h
  obtain ⟨D,d⟩ := can_list h
  refine ⟨_,Ordering.periodic 7 B D,?_⟩
  exact funext fun U => funext fun Q => propext
    ((Ordering.answers (by decide : (7:ℤ) ≤ 7) g D U Q).trans (exactly_listed h d))

def universal (B : Budget) := ∀ L, Rules L → ∃ M, respects B M ∧ visible M = L

theorem universal_iff (d : ∀ i, 0 < B i) : universal B ↔ grows B := by
  refine ⟨?_,fun g _ h => (characterisation g).mpr h⟩
  intro q
  by_contra x
  obtain ⟨b,s,a,c⟩ := short_list x
  obtain ⟨M,p,h⟩ := q _ (necessary (Ordering.write 7 standard (request s)))
  apply not_separated p d a c
  rw [h]
  exact asks_every_piece s

theorem one_lamp_iff (d : ∀ i, 0 < B i) :
    universal B ↔ ∀ (N : Script), ∃ M, respects B M ∧ visible M {0} = visible N {0} := by
  constructor
  · intro q N
    obtain ⟨M,p,h⟩ := q _ (necessary N)
    exact ⟨M,p,congrFun h _⟩
  intro q
  apply (universal_iff d).mpr
  by_contra x
  obtain ⟨b,s,a,c⟩ := short_list x
  obtain ⟨M,p,h⟩ := q (Ordering.write 7 standard (request s))
  apply not_separated p d a c
  rw [h]
  exact asks_every_piece s

end Return.Circles

/- The size criterion does not change when we require one fixed
   distribution of all local observations through an arbitrarily
   prescribed finite diameter. The starting positions have an
   explicit bijection, and the words have their prescribed least
   periods, with every fixed letter returning at bounded gaps. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}

def uniform_family (B : Budget) (a : ℕ) (P : Data → Script) :=
  recurring P ∧
  (∀ D, respects B (P D) ∧ primitive B (P D)) ∧
  (∀ i t, ∃ n, ∀ D E, D n i = E n i → P D i t = P E i t) ∧
  (∀ D E i, ∃ w : Equiv.Perm (Starts (B i)), ∀ t, ∀ y : ℤ, 0 ≤ y → y ≤ a →
     P D i (t.val+y) = P E i ((w t).val+y)) ∧
  (∀ D U Q, visible (P D) U Q ↔ licensed D U Q) ∧
  (∀ L, Rules L → ∃ D, visible (P D) = L)

theorem all_at_once (h : grows B) (a : ℕ) :
    uniform_family B a (write (a+7) B) := by
  have g : (7:ℤ) ≤ a+7 := by omega
  refine ⟨regular g h,fun D => ⟨periodic _ _ _,shortest g B D⟩,one _ _,
    fun D E i => ?_,answers g h,fun L l => ?_⟩
  · obtain ⟨w,k⟩ := equal_counts g B D E i
    exact ⟨w,fun t y u v => k t y u (by omega)⟩
  obtain ⟨D,d⟩ := can_list l
  refine ⟨D,?_⟩
  funext U Q
  exact propext ((answers g h ..).trans (exactly_listed l d))

theorem prescribed (h : ∀ i, 0 < B i) (a : ℕ) :
    grows B ↔ ∃ P, uniform_family B a P := by
  refine ⟨fun g => ⟨_,all_at_once g a⟩,?_⟩
  rintro ⟨P,_,p,_,_,_,v⟩
  apply (universal_iff h).mp
  intro L l
  obtain ⟨D,d⟩ := v _ l
  exact ⟨_,(p D).1,d⟩

def repack (a : ℕ) (B : Budget) (M : Script) := write (a+7) B (catalogue M)

theorem same_facts (h : grows B) (a : ℕ) (M : Script) :
    visible (repack a B M) = visible M := by
  funext U Q
  exact propext ((answers (by omega : (7:ℤ) ≤ a+7) h ..).trans (normal M U Q).symm)

theorem same_statistics (B : Budget) (a : ℕ) (M N : Script) :
    ∀ i, ∃ w : Equiv.Perm (Starts (B i)), ∀ t, ∀ y : ℤ, 0 ≤ y → y ≤ a →
       repack a B M i (t.val+y) = repack a B N i ((w t).val+y) := by
  intro i
  obtain ⟨w,v⟩ := equal_counts (by omega : (7:ℤ) ≤ a+7) B (catalogue M) (catalogue N) i
  exact ⟨w,fun t y u z => v t y u (by omega)⟩

end Return.Circles.Ordering

/- Suppose the inspected diameters are unbounded, perhaps only
   along a sparse subsequence. It now suffices to require one
   particular word from the reference cycle to occur somewhere.
   All questions readable in any matching printing have just
   countably many possible restrictions to that subsequence. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}
variable {R0 : Budget} {s : ℕ → ℕ}

def sees_start (R0 : Budget) (M N : Script) :=
  ∀ i, ∃ t : ℤ, ∀ y : ℤ, 0 ≤ y → y ≤ R0 i → M i y = N i (t+y)

def same_decks (B R0 : Budget) (M N : Script) :=
  ∀ i, ∃ w : Equiv.Perm (Starts (B i)), ∀ t, ∀ y : ℤ, 0 ≤ y → y ≤ R0 i →
    M i (t.val+y) = N i ((w t).val+y)

theorem prefix_present (h : ∀ i, 0 < B i) (e : same_decks B R0 M N) :
    sees_start R0 M N := by
  intro i
  obtain ⟨w,y⟩ := e i
  let z : Starts (B i) := ⟨0,le_rfl,by have := h i;omega⟩
  exact ⟨(w z).val,fun u d b => by simpa [z] using y z u d b⟩

theorem later_big (g : long R0) (k b : ℕ) : ∃ m ≥ k, b < R0 m := by
  induction k generalizing b with
  | zero => obtain ⟨m,h⟩ := g b;exact ⟨m,zero_le _,h⟩
  | succ k ih =>
    obtain ⟨m,l,h⟩ := ih (max b (R0 k))
    exact ⟨m,by by_contra d;rw [show m=k by omega] at h;omega,by omega⟩

theorem long_list (g : long R0) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ m, m ≤ R0 (s m) := by
  choose f a h using later_big g
  let s : ℕ → ℕ := Nat.rec (f 0 0) (fun m j => f (j+1) (m+1))
  refine ⟨s,strictMono_nat_of_lt_succ (fun n => a (s n+1) (n+1)),?_⟩
  intro m
  cases m with
  | zero => exact zero_le _
  | succ m => exact (h (s m+1) (m+1)).le

theorem read_from_start (e : sees_start R0 M N) (a : 2*r ≤ R0 i) (F : Set ℕ) :
    ∃ t, reading M F r i r = reading N F r i t := by
  obtain ⟨t,h⟩ := e i
  refine ⟨t+r,?_⟩
  funext z
  have l : -(r:ℤ) ≤ z.val.1 := z.property.1.1
  have k : z.val.1 ≤ r := z.property.1.2
  unfold reading
  rw [h (r+z.val.1) (by omega) (by omega),add_assoc]

noncomputable def logBook (M : Script) (s : ℕ → ℕ) : Record → Fact
  | (f,r,k,I,V),i => if i ≤ k then i ∈ I
    else code (reading M (↑f : Set ℕ) r (s i) r) ∈ V

theorem restriction (l : StrictMono s) (g : ∀ m, m ≤ R0 (s m))
    (e : sees_start R0 M N) (p : visible N U Q) : Q ∘ s ∈ range (logBook M s) := by
  classical
  obtain ⟨F,r,k,V,b,_,h⟩ := table_iff.mpr p
  obtain ⟨f,a⟩ : ∃ f : Finset ℕ, (↑f : Set ℕ) = F := ⟨_,b.coe_toFinset⟩
  subst F
  obtain ⟨W,y⟩ := list_all V
  let j := max k (2*r)
  refine ⟨(f,r,j,(Finset.range (j+1)).filter (Q ∘ s),W),funext fun i => propext ?_⟩
  by_cases d : i ≤ j
  · simp [logBook,d,Nat.lt_succ_iff]
  have c := g i
  have x := l.id_le i
  obtain ⟨t,w⟩ := read_from_start (i:=s i) (r:=r) e (by dsimp only [j] at d;omega) ↑f
  simp only [logBook,if_neg d,w,y]
  exact h (s i) (by dsimp only [j] at d;omega) t

end Return.Circles.Ordering

/- Even a countable list of reference printings cannot handle
   every single request at unbounded inspection diameters.
   The excluded request depends on the list, and is fixed before
   the comparison printing and observer group are chosen. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}
variable {R0 : Budget} {s : ℕ → ℕ}

theorem excluded (g : long R0) (A : ℕ → Script) :
    ∃ Q : Fact, ∀ k N U, sees_start R0 (A k) N → ¬ visible N U Q := by
  classical
  obtain ⟨s,l,h⟩ := long_list g
  let all := fun x : ℕ × Record => logBook (A x.1) s x.2
  have f := countable_range all
  obtain ⟨v,y⟩ := f.exists_eq_range (range_nonempty _)
  have d : ¬Surjective v := cantor_surjective v
  unfold Surjective at d
  push_neg at d
  obtain ⟨P,b⟩ := d
  obtain ⟨Q,z⟩ := l.injective.surjective_comp_right (γ:=Prop) P
  refine ⟨Q,fun k N U e c => ?_⟩
  obtain ⟨t,w⟩ := restriction l h e c
  have a : P ∈ range all := ⟨(k,t),w.trans z⟩
  rw [y] at a
  exact b _ a.choose_spec

theorem any_request (Q : Fact) : ∃ M, visible M {0} Q := by
  classical
  let D : Data := fun _ i => decide (Q i)
  let n := Nat.pair (name {0}) 0
  have p : access {0} n := by simp [access,subject,n]
  have h : bit D n = Q := by funext i;simp [bit,D]
  exact ⟨_,h ▸ readable (by decide : (7:ℤ) ≤ 7) grows_standard D p⟩

def from_library (B R0 : Budget) :=
  ∃ A : ℕ → Script, ∀ M, ∃ k N, respects B N ∧ sees_start R0 (A k) N ∧
    visible N {0} = visible M {0}

theorem two_limits (h : ∀ i, 0 < B i) (f : from_library B R0) :
    grows B ∧ ∃ a, ∀ i, R0 i ≤ a := by
  obtain ⟨A,w⟩ := f
  constructor
  · apply (universal_iff h).mp
    apply (one_lamp_iff h).mpr
    intro M
    obtain ⟨_,N,b,_,p⟩ := w M
    exact ⟨N,b,p⟩
  by_contra d
  push_neg at d
  obtain ⟨Q,y⟩ := excluded d A
  obtain ⟨M,q⟩ := any_request Q
  obtain ⟨k,N,_,e,l⟩ := w M
  exact y k N {0} e (by rwa [l])

end Return.Circles.Ordering

/- One fixed set of exact local statistics can support every
   possible menu if and only if the lengths tend to infinity and
   the inspection diameters are bounded. The same two conditions
   characterise the weaker countable-library demand for one reader. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}
variable {R0 : Budget} {s : ℕ → ℕ}

def full_range (B R0 : Budget) :=
  ∃ M, respects B M ∧ primitive B M ∧ frequent M ∧
    ∀ L, Rules L → ∃ N, respects B N ∧ primitive B N ∧ frequent N ∧
      same_decks B R0 M N ∧ visible N = L

theorem implies_library (h : ∀ i, 0 < B i) (f : full_range B R0) :
    from_library B R0 := by
  obtain ⟨M,_,_,_,w⟩ := f
  refine ⟨fun _ => M,fun P => ?_⟩
  obtain ⟨N,l,_,_,d,e⟩ := w _ (necessary P)
  exact ⟨0,N,l,prefix_present h d,congrFun e _⟩

theorem all_requested (h : grows B) (d : ∃ a, ∀ i, R0 i ≤ a) : full_range B R0 := by
  obtain ⟨a,y⟩ := d
  let D : Data := fun _ _ => false
  have g : (7:ℤ) ≤ a+7 := by omega
  refine ⟨write (a+7) B D,periodic _ _ _,shortest g _ _,letters_late g h D,fun L l => ?_⟩
  obtain ⟨_,s,_,p,_,w⟩ := all_at_once h a
  obtain ⟨E,e⟩ := w _ l
  refine ⟨_,(s E).1,(s E).2,letters_late g h E,fun i => ?_,e⟩
  obtain ⟨v,m⟩ := p D E i
  have b := y i
  exact ⟨v,fun t u c z => m t u c (by omega)⟩

theorem decks_iff (h : ∀ i, 0 < B i) :
    full_range B R0 ↔ grows B ∧ ∃ a, ∀ i, R0 i ≤ a :=
  ⟨fun f => two_limits h (implies_library h f), fun f => all_requested f.1 f.2⟩

theorem library_iff (h : ∀ i, 0 < B i) :
    from_library B R0 ↔ full_range B R0 :=
  ⟨fun f => (decks_iff h).mpr (two_limits h f),implies_library h⟩

end Return.Circles.Ordering

#print axioms Return.Circles.cycle_entry
#print axioms Return.Circles.same_stamp
#print axioms Return.Circles.short_read
#print axioms Return.Circles.frequent_value
#print axioms Return.Circles.short_list
#print axioms Return.Circles.not_separated
#print axioms Return.Circles.grows_standard
#print axioms Return.Circles.asks_every_piece
#print axioms Return.Circles.characterisation
#print axioms Return.Circles.universal_iff
#print axioms Return.Circles.one_lamp_iff
#print axioms Return.Circles.Ordering.all_at_once
#print axioms Return.Circles.Ordering.prescribed
#print axioms Return.Circles.Ordering.same_facts
#print axioms Return.Circles.Ordering.same_statistics
#print axioms Return.Circles.Ordering.prefix_present
#print axioms Return.Circles.Ordering.later_big
#print axioms Return.Circles.Ordering.long_list
#print axioms Return.Circles.Ordering.read_from_start
#print axioms Return.Circles.Ordering.restriction
#print axioms Return.Circles.Ordering.excluded
#print axioms Return.Circles.Ordering.any_request
#print axioms Return.Circles.Ordering.two_limits
#print axioms Return.Circles.Ordering.implies_library
#print axioms Return.Circles.Ordering.all_requested
#print axioms Return.Circles.Ordering.decks_iff
#print axioms Return.Circles.Ordering.library_iff
