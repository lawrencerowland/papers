import Schedules

/- An independent observation problem. At each position of each
   cycle exactly one letter is printed. Inspect a fixed finite list
   of letters at finitely many offsets. A fact about cycles is
   readable if one such rule works at every starting position,
   with finite exceptions. The cycles themselves are finite.
   An equivalent form is separation by one finite window. -/
open Set Function
namespace Return.Circles
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}

abbrev Data := ℕ → ℕ → Bool
abbrev Fact := ℕ → Prop
variable {D E : Data} {Q R : Fact} {H : Set ℕ}

def grows (B : Budget) := ∀ k : ℤ, ∃ b, ∀ i > b, k < (B i:ℤ)

def reading (M : Script) (F : Set ℕ) (r i : ℕ) (t : ℤ) : Picture F r :=
  fun e => e.val.2 = M i (t+e.val.1)

def tells (M : Script) (F : Set ℕ) (r k : ℕ) (Q : Fact) :=
  ∀ i > k, ∀ j > k, ∀ t u,
    reading M F r i t = reading M F r j u → (Q i ↔ Q j)

def visible (M : Script) (U : Set ℕ) (Q : Fact) :=
  ∃ (F : Set ℕ) (r k : ℕ), F.Finite ∧ F ⊆ U ∧ tells M F r k Q

def table (M : Script) (U : Set ℕ) (Q : Fact) :=
  ∃ (F : Set ℕ) (r k : ℕ) (V : Picture F r → Prop),
    F.Finite ∧ F ⊆ U ∧ ∀ i > k, ∀ t, V (reading M F r i t) ↔ Q i

theorem table_iff : table M U Q ↔ visible M U Q := by
  constructor
  · rintro ⟨F,r,k,V,f,l,d⟩
    refine ⟨F,r,k,f,l,fun i a j b t u e => ?_⟩
    rw [←d i a t,←d j b u,e]
  rintro ⟨F,r,k,f,l,d⟩
  let V := fun w : Picture F r => ∃ i > k, ∃ t, Q i ∧ reading M F r i t = w
  refine ⟨F,r,k,V,f,l,fun i a t => ⟨?_,fun q => ⟨i,a,t,q,rfl⟩⟩⟩
  rintro ⟨j,b,u,q,e⟩
  exact (d j b i a u t e).mp q

theorem less_reading (e : reading M H m i t = reading M H m j u)
    (s : F ⊆ H) (d : r ≤ m) : reading M F r i t = reading M F r j u := by
  funext p
  have a : -(r:ℤ) ≤ p.val.1 := p.property.1.1
  have b : p.val.1 ≤ r := p.property.1.2
  exact congrFun e ⟨p.val,⟨by omega,by omega⟩,s p.property.2⟩

theorem signals :
    signal (reading M F r i t) u ↔ -(r:ℤ) ≤ u ∧ u ≤ r ∧ M i (t+u) ∈ F := by
  constructor
  · rintro ⟨j,⟨⟨a,b⟩,y⟩,z⟩
    change j = M i (t+u) at z
    exact ⟨a,b,z ▸ y⟩
  rintro ⟨a,b,y⟩
  exact ⟨_,⟨⟨a,b⟩,y⟩,rfl⟩

def access (U : Set ℕ) (n : ℕ) :=
  (subject n).Nonempty ∧ (↑(subject n) : Set ℕ) ⊆ U

def bit (D : Data) (n : ℕ) : Fact := fun i => D n i = true

def agree (D : Data) (U : Set ℕ) (m i j : ℕ) :=
  ∀ n < m, access U n → D n i = D n j

def licensed (D : Data) (U : Set ℕ) (Q : Fact) :=
  ∃ m k, ∀ i > k, ∀ j > k, agree D U m i j → (Q i ↔ Q j)

theorem always_readable (a : access U n) (D : Data) : licensed D U (bit D n) :=
  ⟨n+1,0,fun _ _ _ _ h => by unfold bit;rw [h _ (Nat.lt_succ_self n) a]⟩

end Return.Circles

/- Reading finitely many available facts costs a larger finite
   window. What is read at each of the successive windows can
   be used together. -/
open Set Function
namespace Return.Circles
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}

theorem see_more (a : visible M F Q) (l : F ⊆ U) : visible M U Q := by
  obtain ⟨H,r,k,f,y,q⟩ := a
  exact ⟨H,r,k,f,y.trans l,q⟩

theorem all_finite (p : ∀ n, access U n → visible M U (bit D n)) (m : ℕ) :
    ∃ (F : Set ℕ) (r k : ℕ), F.Finite ∧ F ⊆ U ∧ ∀ i > k, ∀ j > k,
      ∀ t u, reading M F r i t = reading M F r j u → agree D U m i j := by
  induction m with
  | zero => exact ⟨∅,0,0,finite_empty,empty_subset _,fun _ _ _ _ _ _ _ _ b => by omega⟩
  | succ m ih =>
    obtain ⟨F,r,k,f,l,q⟩ := ih
    by_cases a : access U m
    · obtain ⟨H,b,n,h,s,y⟩ := p m a
      refine ⟨F ∪ H,max r b,max k n,f.union h,union_subset l s,
        fun i x j z t u e v d c => ?_⟩
      rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|g
      · have u' := y i (by omega) j (by omega) _ _
          (less_reading e (subset_union_right ..) (le_max_right ..))
        exact Bool.eq_iff_iff.mpr u'
      exact q _ (by omega) _ (by omega) _ _
        (less_reading e (subset_union_left ..) (le_max_left ..)) _ g c
    refine ⟨F,r,k,f,l,fun i x j z t u e v d c => ?_⟩
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|g
    · exact (a c).elim
    exact q i x j z t u e v g c

theorem together (p : ∀ n, access U n → visible M U (bit D n))
    (h : licensed D U Q) : visible M U Q := by
  obtain ⟨m,k,g⟩ := h
  obtain ⟨F,r,b,f,l,d⟩ := all_finite p m
  exact ⟨F,r,max k b,f,l,fun i a j v t u e =>
    g _ (by omega) _ (by omega) (d i (by omega) j (by omega) t u e)⟩

end Return.Circles

/- The necessary rules on a proposed assignment of information.
   Each observer group receives a countable Boolean algebra.
   Finite exceptions are free and are all the empty group has.
   A fact can persist on enlarging a group, and some finite
   part of that group already reads the fact. -/
open Set Function
namespace Return.Circles
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}

abbrev Menu := Set ℕ → Stock ℕ
variable {L : Menu}

def simple (Q : Fact) := ∃ (k : ℕ) (a : Prop), ∀ i > k, Q i ↔ a

structure Rules (L : Menu) : Prop where
  bool : ∀ U, Closed (L U)
  count : ∀ U, {P | L U P}.Countable
  base : ∀ U P, simple P → L U P
  empty : ∀ P, L ∅ P → simple P
  more : ∀ {F U}, F ⊆ U → Incl (L F) (L U)
  finite : ∀ U P, L U P → ∃ F : Set ℕ, F.Finite ∧ F ⊆ U ∧ L F P

theorem same_finite (p : simple Q) : visible M U Q := by
  obtain ⟨k,b,t⟩ := p
  exact ⟨∅,0,k,finite_empty,empty_subset _,fun i h j g _ _ _ =>
    (t _ h).trans (t _ g).symm⟩

theorem only_finite (h : visible M ∅ Q) : simple Q := by
  obtain ⟨F,r,k,_,l,e⟩ := h
  exact ⟨k,Q (k+1),fun i g =>
    e i g (k+1) (Nat.lt_succ_self _) 0 0 (funext fun a => (l a.property.2).elim)⟩

theorem finite_part (h : visible M U Q) :
    ∃ F : Set ℕ, F.Finite ∧ F ⊆ U ∧ visible M F Q := by
  obtain ⟨F,r,k,f,l,e⟩ := h
  exact ⟨F,f,l,F,r,k,f,Subset.refl _,e⟩

theorem boolean (M : Script) (U : Set ℕ) : Closed (visible M U) := by
  constructor
  · intro P
    exact same_finite ⟨0,P,fun _ _ => Iff.rfl⟩
  · rintro P ⟨F,r,k,f,l,d⟩
    exact ⟨F,r,k,f,l,fun i a j b t u e => not_congr (d i a j b t u e)⟩
  rintro P Q ⟨F,r,k,f,l,d⟩ ⟨H,m,b,h,s,w⟩
  exact ⟨F ∪ H,max r m,max k b,f.union h,union_subset l s,
    fun i a j v t u e => and_congr
      (d i (by omega) j (by omega) t u (less_reading e (subset_union_left ..) (le_max_left ..)))
      (w i (by omega) j (by omega) t u (less_reading e (subset_union_right ..) (le_max_right ..)))⟩

abbrev Record := Finset ℕ × ℕ × ℕ × Finset ℕ × Choices

noncomputable def decode (M : Script) : Record → Fact
  | (f,r,k,I,V),i => if i ≤ k then i ∈ I else code (reading M (↑f : Set ℕ) r i 0) ∈ V

theorem small (M : Script) (U : Set ℕ) : {P | visible M U P}.Countable := by
  classical
  apply (Set.countable_range (decode M)).mono
  intro P h
  obtain ⟨F,r,k,V,f,_,d⟩ := table_iff.mpr h
  obtain ⟨s,a⟩ : ∃ s : Finset ℕ, (↑s : Set ℕ) = F := ⟨_,f.coe_toFinset⟩
  subst F
  obtain ⟨W,y⟩ := list_all V
  refine ⟨(s,r,k,(Finset.range (k+1)).filter P,W),funext fun i => propext ?_⟩
  by_cases t : i ≤ k
  · simp [decode,t,Nat.lt_succ_iff]
  simp only [decode,if_neg t,y]
  exact d _ (lt_of_not_ge t) _

theorem necessary (M : Script) : Rules (visible M) :=
  ⟨boolean M,small M,fun _ _ => same_finite,fun _ => only_finite,
    fun l _ h => see_more h l,fun _ _ => finite_part⟩

end Return.Circles

/- On late rows, any predicate determined by a finite selection
   of permitted bits belongs to every Boolean algebra containing
   those bits and the finite sets. -/
open Set Function
namespace Return.Circles
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

theorem truth_table {J : Type} [Finite J] (a : Closed T) (P : J → ℕ → Bool)
    (p : ∀ j, T (fun i => P j i = true)) (V : (J → Bool) → Prop) :
    T (fun i => V (fun j => P j i)) := by
  classical
  have q : ∀ (v : J → Bool), T (fun i => (fun j => P j i) = v) := by
    intro v
    have z : ∀ j, T (fun i => P j i = v j) := by
      intro j
      cases v j with
      | true => exact p j
      | false =>
        have t := a.neg _ (p j)
        simpa using t
    have d := a.neg _ (Modal.gathers a _ (fun j => a.neg _ (z j)))
    simpa only [not_exists,not_not,funext_iff] using d
  have z := Modal.gathers a (fun v i => (fun j => P j i) = v ∧ V v)
    (fun v => a.meet _ _ (q v) (a.const _))
  simpa using z

theorem adjust (h : Rules L) (p : L U Q) (a : ∀ i > k, Q i ↔ R i) :
    L U R := by
  have b : L U (fun i => i ≤ k ∧ R i) :=
    h.base _ _ ⟨k,False,fun i l => iff_of_false (fun q => l.not_le q.1) id⟩
  have d : L U (fun i => k < i) := h.base _ _ ⟨k,True,fun _ y => iff_of_true y trivial⟩
  have y := h.bool U
  have g := y.neg _ (y.meet _ _ (y.neg _ b) (y.neg _ (y.meet _ _ d p)))
  convert g using 1
  funext i
  rcases le_or_lt i k with z|z
  · simp [z,z.not_lt]
  simp [z,z.not_le,a i z]

theorem close_license (h : Rules L) (p : ∀ n, access U n → L U (bit D n))
    (x : licensed D U Q) : L U Q := by
  obtain ⟨m,k,e⟩ := x
  let J := {n : ℕ // n < m ∧ access U n}
  have f : {n : ℕ | n < m ∧ access U n}.Finite :=
    (finite_lt_nat m).subset fun _ t => t.1
  letI : Finite J := f.to_subtype
  let P := fun j : J => D j.val
  let V := fun w : J → Bool => ∃ i > k, Q i ∧ (fun j => P j i) = w
  have z := truth_table (h.bool U) P (fun j => p _ j.property.2) V
  refine adjust (k:=k) h z (fun i a => ⟨?_,fun g => ⟨i,a,g,rfl⟩⟩)
  rintro ⟨j,b,g,d⟩
  exact (e j b i a (fun n l t => congrFun d ⟨n,l,t⟩)).mp g

end Return.Circles

/- List each finite observer group's facts with repetitions.
   A single colouring realises all these algebras exactly.
   The enumeration uses choice. Given the list as input the
   colouring works uniformly, consulting one bit per position. -/
open Set Function
namespace Return.Circles
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

def lists (D : Data) (L : Menu) :=
  (∀ n, L (↑(subject n) : Set ℕ) (bit D n)) ∧
  ∀ f : Finset ℕ, ∀ P, L (↑f : Set ℕ) P → ∃ n, subject n = f ∧ bit D n = P

theorem can_list (h : Rules L) : ∃ D : Data, lists D L := by
  classical
  have y : ∀ f : Finset ℕ, ∃ g : ℕ → Fact, {P | L (↑f : Set ℕ) P} = range g :=
    fun f => (h.count _).exists_eq_range ⟨_,(h.bool _).const True⟩
  choose g a using y
  let D : Data := fun n i => decide (g (subject n) (challenge n) i)
  have e : ∀ n, bit D n = g (subject n) (challenge n) := fun n => by
    funext i; simp [D,bit]
  refine ⟨D,fun n => ?_,fun f P q => ?_⟩
  · change bit D n ∈ {P | L (↑(subject n) : Set ℕ) P}
    rw [a,e];exact mem_range_self _
  have w : P ∈ {P | L (↑f : Set ℕ) P} := q
  rw [a] at w
  obtain ⟨j,rfl⟩ := w
  exact ⟨Nat.pair (name f) j,by simp [subject],by simp [e,subject,challenge]⟩

theorem exactly_listed (h : Rules L) (d : lists D L) :
    licensed D U Q ↔ L U Q := by
  constructor
  · exact close_license h (fun n a => h.more a.2 _ (d.1 n))
  intro p
  obtain ⟨F,f,l,y⟩ := h.finite _ _ p
  by_cases a : F.Nonempty
  · obtain ⟨n,e,u⟩ := d.2 f.toFinset Q (by rwa [f.coe_toFinset])
    rw [←u]
    apply always_readable
    unfold access
    rw [e,f.coe_toFinset]
    exact ⟨f.toFinset_nonempty.mpr a,l⟩
  rw [not_nonempty_iff_eq_empty.mp a] at y
  obtain ⟨k,b,g⟩ := h.empty _ y
  exact ⟨0,k,fun i s j v _ => (g _ s).trans (g _ v).symm⟩

def frequent (M : Script) := ∀ j, ∃ r k : ℕ, ∀ i > k, ∀ t, ∃ u, around t r u ∧ M i u = j

def long (B : Budget) := ∀ b, ∃ i, b < B i
theorem one_intact (d : 0 < l) (h : u+l < v) (a : v+l-u < p) :
    (u+l)%p = u%p+l ∨ (v+l)%p = v%p+l := by
  have y : 0 < p := by omega
  have q := Int.emod_nonneg u y.ne'
  have z := Int.emod_lt_of_pos u y
  by_cases b : u%p+l < p
  · exact Or.inl (reduce_offset _ _ (by omega) b)
  right
  have m := rolled u (v-u) (by omega : p ≤ u%p+(v-u)) (by omega)
  rw [show u+(v-u)=v by omega] at m
  exact reduce_offset _ _ (by omega) (by omega)
end Return.Circles

/- Enumerate without deciding validity. A finite rule is tried on
   larger rectangles of rows and offsets. Upon seeing two answers
   on a late row it falls silent forever. Even a bad guess therefore
   names a valid fact, one with finite support. -/
open Set Function
namespace Return.Circles
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}
variable {f I : Finset ℕ} {W : Choices} {z : ℕ}

def copy (M : Script) (f : Finset ℕ) (r i : ℕ) (t : ℤ) : View :=
  (rect f r).filter fun e => e.2 = M i (t+e.1)

theorem copy_eq : code (reading M (↑f : Set ℕ) r i t) = copy M f r i t := by
  ext e
  rw [in_code,copy,Finset.mem_filter,in_rect]
  exact ⟨fun ⟨h,y⟩ => ⟨h,y⟩,fun ⟨h,y⟩ => ⟨h,y⟩⟩

def survives (M : Script) (f : Finset ℕ) (r k : ℕ) (W : Choices) (z : ℕ) :=
  ∀ i ∈ Finset.range (z+1), k < i →
    ∀ t ∈ Finset.Icc (-(z:ℤ)) z, copy M f r i t ∈ W ↔ copy M f r i 0 ∈ W

instance scan_dec (M : Script) (f : Finset ℕ) (r k : ℕ) (W : Choices) (z : ℕ) :
    Decidable (survives M f r k W z) := by
  unfold survives
  infer_instance

def uniform (M : Script) (f : Finset ℕ) (r k : ℕ) (W : Choices) :=
  ∀ i > k, ∀ t, copy M f r i t ∈ W ↔ copy M f r i 0 ∈ W

theorem good (p : uniform M f r k W) (z : ℕ) : survives M f r k W z :=
  fun i _ h t _ => p i h t

theorem fails (p : ¬uniform M f r k W) :
    ∃ b, ∀ z > b, ¬survives M f r k W z := by
  unfold uniform at p
  by_contra e
  push_neg at e
  apply p
  intro i h t
  obtain ⟨z,l,d⟩ := e (i+t.natAbs)
  exact d i (Finset.mem_range.mpr (by omega)) h t (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)

abbrev Trial := ℕ × ℕ × Finset ℕ × Choices
def tryRule (M : Script) (f : Finset ℕ) : Trial → ℕ → Bool
  | (r,k,I,W),i => if i ≤ k then decide (i ∈ I)
    else decide (survives M f r k W i ∧ copy M f r i 0 ∈ W)

theorem safe (M : Script) (f : Finset ℕ) (a : Trial) :
    visible M (↑f : Set ℕ) (fun i => tryRule M f a i = true) := by
  obtain ⟨r,k,I,W⟩ := a
  by_cases h : uniform M f r k W
  · apply table_iff.mp
    refine ⟨_,r,k,fun w => code w ∈ W,f.finite_toSet,Subset.refl _,fun i d t => ?_⟩
    simp only [copy_eq,tryRule,if_neg d.not_le,decide_eq_true_eq,good h i,true_and]
    exact h i d t
  obtain ⟨b,q⟩ := fails h
  apply same_finite
  refine ⟨max b k,False,fun i l => ?_⟩
  simp [tryRule,show ¬i≤k by omega,q i (by omega)]

end Return.Circles

/- For any incoming script, even one without known periods,
   uniformly list all and only the facts of every finite group.
   With any growing choice of output periods, reprint a single
   letter per site without changing any group's information. -/
open Set Function
namespace Return.Circles
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}
variable {f I : Finset ℕ} {W : Choices} {z : ℕ}

theorem captures (p : visible M (↑f : Set ℕ) Q) :
    ∃ a : Trial, (fun i => tryRule M f a i = true) = Q := by
  classical
  obtain ⟨F,r,k,_,l,y⟩ := p
  have z : tells M (↑f : Set ℕ) r k Q :=
    fun i d j a t u e => y i d j a t u (less_reading e l le_rfl)
  let V := fun w : Picture (↑f : Set ℕ) r =>
    ∃ i > k, ∃ t, Q i ∧ reading M (↑f : Set ℕ) r i t = w
  obtain ⟨W,a⟩ := list_all V
  have d : ∀ i > k, ∀ t, copy M f r i t ∈ W ↔ Q i := by
    intro i h t
    rw [←copy_eq,a]
    refine ⟨?_,fun u => ⟨i,h,t,u,rfl⟩⟩
    rintro ⟨j,b,v,u,e⟩
    exact (z j b i h v t e).mp u
  have w : uniform M f r k W := fun i h t => (d i h t).trans (d i h 0).symm
  refine ⟨(r,k,(Finset.range (k+1)).filter Q,W),funext fun i => propext ?_⟩
  by_cases t : i ≤ k
  · simp [tryRule,t,Nat.lt_succ_iff]
  simp only [tryRule,if_neg t,decide_eq_true_eq,good w i,true_and]
  exact d _ (lt_of_not_ge t) _

def catalogue (M : Script) : Data := fun n =>
  tryRule M (subject n) ((Denumerable.eqv Trial).symm (challenge n))

theorem catalogue_exact (M : Script) : lists (catalogue M) (visible M) := by
  refine ⟨fun n => safe _ _ _,fun f Q p => ?_⟩
  obtain ⟨a,y⟩ := captures p
  let n := Nat.pair (name f) (Denumerable.eqv Trial a)
  have w : subject n = f := by simp [subject,n]
  have c : (Denumerable.eqv Trial).symm (challenge n) = a :=
    by simp [challenge,n]
  refine ⟨n,w,?_⟩
  change (fun i => tryRule M (subject n) ((Denumerable.eqv Trial).symm (challenge n)) i = true) = Q
  rw [w,c]
  exact y

theorem normal (M : Script) (U : Set ℕ) (Q : Fact) :
    visible M U Q ↔ licensed (catalogue M) U Q :=
  (exactly_listed (necessary M) (catalogue_exact M)).symm
end Return.Circles

#print axioms Return.Circles.table_iff
#print axioms Return.Circles.less_reading
#print axioms Return.Circles.signals
#print axioms Return.Circles.always_readable
#print axioms Return.Circles.see_more
#print axioms Return.Circles.all_finite
#print axioms Return.Circles.together
#print axioms Return.Circles.same_finite
#print axioms Return.Circles.only_finite
#print axioms Return.Circles.finite_part
#print axioms Return.Circles.boolean
#print axioms Return.Circles.small
#print axioms Return.Circles.necessary
#print axioms Return.Circles.truth_table
#print axioms Return.Circles.adjust
#print axioms Return.Circles.close_license
#print axioms Return.Circles.can_list
#print axioms Return.Circles.exactly_listed
#print axioms Return.Circles.one_intact
#print axioms Return.Circles.copy_eq
#print axioms Return.Circles.good
#print axioms Return.Circles.fails
#print axioms Return.Circles.safe
#print axioms Return.Circles.captures
#print axioms Return.Circles.catalogue_exact
#print axioms Return.Circles.normal
