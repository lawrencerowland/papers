import Families

/- The permissible pairs can be announced before any of the
   requests are known. Both copies of a tile use the same bit. -/
open Set Function
namespace Return.Circles.Collections
open Track Rates Ordering Exchange Geometry Placement
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N T : Script} {Q R : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {P : Plan} {s : Finset ℤ}
variable {α : Type} {A : α → Menu}
variable {W : Data} {live : ℕ → Prop}

def candidates (P : Plan) (i b k : ℕ) :=
  ((Finset.univ : Finset Bool) ×ˢ eligible b k).image fun u => site P i b u.1 u.2

def allowed (P : Plan) (B C : Budget) (i : ℕ) :=
  Placement.locations P i (B i) ∩ candidates P i (B i) (C i)

theorem sub {i : ℕ} : allowed P B C i ⊆ Placement.locations P i (B i) :=
  Finset.inter_subset_left _ _

theorem cost (P : Plan) (B C : Budget) (i : ℕ) : (allowed P B C i).card ≤ C i := by
  refine (Finset.card_le_card (Finset.inter_subset_right (Placement.locations P i (B i)) (candidates P i (B i) (C i)))).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product,show (Finset.univ : Finset Bool).card = 2 by decide]
  exact cheap _ _

theorem legal (d : 0 < B i) (P : Plan) (C : Budget) : proper (B i) (allowed P B C i) := by
  obtain ⟨p,q⟩ := proper_list d P i
  exact ⟨fun _ v => p _ (sub v),fun _ v _ h => q _ (sub v) _ (sub h)⟩

def possible (P : Plan) (B C : Budget) (W : Data) (X : Paint) :=
  ∀ i x, valid P (B i) x → x ∉ eligible (B i) (C i) → X i x = W (task x) i

theorem swaps {X Y : Paint} (d : 0 < B i)
    (p : possible P B C W X) (q : possible P B C W Y) :
    swapped (B i) (allowed P B C i) (printed P B X i) (printed P B Y i) := by
  refine ⟨fun _ v => (adjacent_only d P X Y).1 _ (sub v),fun t a b l s => ?_⟩
  simp only [printed,Int.emod_eq_of_lt a b]
  by_contra e
  obtain ⟨c,x,h,w,f⟩ := differ a e
  have r : x ∈ eligible (B i) (C i) :=
    by_contra fun z => w ((p i x h z).trans (q i x h z).symm)
  have v : site P i (B i) c x ∈ allowed P B C i := Finset.mem_inter.mpr
    ⟨sites.mpr ⟨c,x,h,rfl⟩,Finset.mem_image.mpr ⟨(c,x),Finset.mem_product.mpr
      ⟨Finset.mem_univ _,r⟩,rfl⟩⟩
  rcases f with rfl|rfl
  · exact l v
  apply s
  rwa [add_sub_cancel_right]

open scoped Classical

noncomputable def adapt (C : Budget) (D : Data) (live : ℕ → Prop) : Paint :=
  fun i x => if ¬live (task x) ∧ 4*x ≤ (C i:ℤ) then defaultBit x else D (task x) i

theorem within (a : ∀ i, 0 < B i) (p : Request B C W L D live) (P : Plan) :
    possible P B C W (adapt C D live) := by
  intro i x h v
  have y := mt (takes (k:=C i) (a i) h) v
  have b : ¬ 4*x ≤ (C i:ℤ) := fun e => y (Or.inl e)
  have l : (task x+1)*C i < B i := lt_of_not_ge fun e => y (Or.inr e)
  have f : D (task x) i = W (task x) i := Bool.eq_iff_iff.mpr (p.match_outside _ i l)
  simp only [adapt,b,and_false,if_false,f]

theorem all_requested (g : grows B) (h : Rules L)
    (p : Request B C W L D live) (P : Plan) (s : L U Q) :
    visible (printed P B (adapt C D live)) U Q := by
  obtain ⟨F,f,v,u⟩ := h.finite _ _ s
  by_cases a : F.Nonempty
  · obtain ⟨n,e,b,rfl⟩ := p.full f.toFinset Q (by rwa [f.coe_toFinset])
    have l : access U n := by
      unfold access
      rw [e,f.coe_toFinset]
      exact ⟨f.toFinset_nonempty.mpr a,v⟩
    exact column g P _ l (fun i x z => by simp [adapt,z,b,bit])
  rw [not_nonempty_iff_eq_empty.mp a] at u
  exact same_finite (h.empty _ u)

end Return.Circles.Collections

/- For one fixed observation use only finitely many possible
   quiet positions. A row with enough edits can match the
   quiet view of every row with the same live answers. -/
open Set Function
namespace Return.Circles.Collections
open Track Rates Ordering Exchange Geometry Placement
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N T : Script} {Q R : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {P : Plan} {s : Finset ℤ}
variable {α : Type} {A : α → Menu}
variable {W : Data} {live : ℕ → Prop}

def same_live (D : Data) (live : ℕ → Prop) (U : Set ℕ) (m i j : ℕ) :=
  ∀ n < m, access U n → live n → D n i = D n j

def separates (C : Budget) (D : Data) (live : ℕ → Prop) (U : Set ℕ) (Q : Fact) :=
  ∃ m k e, ∀ i > k, ∀ j > k, same_live D live U m i j →
    (agree D U m i j ∨ e ≤ C j) → (Q i ↔ Q j)

theorem enough_room {H G : Finset ℕ} (p : agreeing H r D i)
    (a : same_live D live U (2*r+1) i j)
    (v : agree D U (2*r+1) i j ∨ (4*(x+r)).toNat ≤ C j) :
    clean (adapt C D live) G U r H x j := by
  intro y h _ w k l
  unfold adapt
  split
  · rfl
  rename_i b
  have d : D (task y) i = D (task y) j := by
    rcases v with v|v
    · exact v _ k l
    apply a _ k l
    by_contra t
    unfold around at h
    rw [Int.toNat_le] at v
    exact b ⟨t,by omega⟩
  apply Bool.eq_iff_iff.mpr
  simp only [defaultBit,w,decide_eq_true_eq,p _ k,d]

theorem necessary_match (g : grows B) (e : visible (printed P B (adapt C D live)) U Q) :
    separates C D live U Q := by
  classical
  obtain ⟨F,r,k,f,l,y⟩ := e
  let V := (Finset.range (2*r+1)).powerset
  choose b x t w using fun h : V => common_quiet g P f l r h.val
  obtain ⟨m,c⟩ := (finite_range b).bddAbove
  let space := fun h => (4*(x h+r)).toNat
  obtain ⟨z,v⟩ := (finite_range space).bddAbove
  refine ⟨2*r+1,max k m,z,fun i a j d u o => ?_⟩
  let W := (Finset.range (2*r+1)).filter fun n => D n i = true
  let h : V := ⟨W,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have s : agreeing h.val r D i := fun n q => by simp [h,W,q]
  have p := c (mem_range_self (f:=b) h)
  have q := v (mem_range_self (f:=space) h)
  apply y _ (by omega) _ (by omega) _ _ (w h _ i (by omega) j (by omega) ?_ ?_)
  · exact enough_room s (fun _ _ _ _ => rfl) (Or.inl fun _ _ _ => rfl)
  exact enough_room s u (o.imp id (fun o0 => q.trans o0))

end Return.Circles.Collections

/- A finite list of live answers cuts the rows into finitely
   many classes. On a class containing a sufficiently expensive
   row, the common-view test decides everything. On each other
   class the stipulated local agreement is enough. -/
open Set Function
namespace Return.Circles.Collections
open Track Rates Ordering Exchange Geometry Placement
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N T : Script} {Q R : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {P : Plan} {s : Finset ℤ}
variable {α : Type} {A : α → Menu}
variable {W : Data} {live : ℕ → Prop}
variable {o : α}

def confined (C : Budget) (D : Data) (live : ℕ → Prop) (U : Set ℕ) (m k w : ℕ) : Fact :=
  fun i => k < i ∧ ¬∃ j > k, w ≤ C j ∧ same_live D live U m i j

theorem small_support (C : Budget) (D : Data) (live : ℕ → Prop) (U : Set ℕ) (m k w : ℕ) :
    bounded_on C (confined C D live U m k w) := by
  refine ⟨w,fun i h => le_of_not_gt fun l => h.2 ⟨i,h.1,l.le,?_⟩⟩
  exact fun _ _ _ _ => rfl

theorem same_support (i0 : k < i) (j0 : k < j) (p : same_live D live U m i j) :
    confined C D live U m k w i ↔ confined C D live U m k w j := by
  constructor
  · refine fun h => ⟨j0,?_⟩
    rintro ⟨s,y,u,e⟩
    exact h.2 ⟨s,y,u,fun n v a d => (p n v a d).trans (e n v a d)⟩
  refine fun h => ⟨i0,?_⟩
  rintro ⟨s,y,u,e⟩
  exact h.2 ⟨s,y,u,fun n v a d => (p n v a d).symm.trans (e n v a d)⟩

theorem known_support (h : Rules L) (a : Request B C W L D live)
    (U : Set ℕ) (m k w : ℕ) : L U (confined C D live U m k w) := by
  classical
  let E : Data := fun n i => if live n then D n i else false
  refine close_license (D:=E) h ?_ ⟨m,k,fun i i0 j j0 z => same_support i0 j0 ?_⟩
  · intro n v
    by_cases l : live n
    · have q : bit E n = bit D n := by funext i;simp [bit,E,l]
      rw [q]
      exact h.more v.2 _ (a.correct n l)
    have q : bit E n = fun _ => False := by funext i;simp [bit,E,l]
    rw [q]
    exact (h.bool _).const False
  intro n p v l
  simpa only [E,if_pos l] using z n p v

theorem account (h : ∀ y, Rules (A y)) (a : Request B C W (A o) D live)
    (w : proper_source A W) (s : on_small_sets C A) (y : separates C D live U Q) :
    A o U Q := by
  classical
  obtain ⟨m,k,r,y⟩ := y
  let R := confined C D live U m k r
  let E : Data := fun n i => if live n then D n i else decide (R i ∧ bit D n i)
  have f : ∀ n, access U n → A o U (bit E n) := by
    intro n v
    by_cases l : live n
    · have q : bit E n = bit D n := by funext i;simp [bit,E,l]
      rw [q]
      exact (h o).more v.2 _ (a.correct n l)
    have b : A o U R := known_support (h o) a U m k r
    have q : bit E n = fun i => R i ∧ bit W n i := by
      funext i
      simp [E,bit,l,a.inactive n l]
    rw [q]
    rcases w n with ⟨j,u⟩|u
    · exact s o j U _ _ b (small_support ..) ((h j).more v.2 _ u)
    exact ((h o).bool U).meet _ _ b ((h o).base _ _ u)
  refine close_license (h o) f ⟨m,k,fun i i0 j j0 z => ?_⟩
  have d : same_live D live U m i j :=
    fun n p v l => by simpa only [E,if_pos l] using z n p v
  by_cases e : ∃ t > k, r ≤ C t ∧ same_live D live U m i t
  · obtain ⟨t,g,b,c⟩ := e
    refine (y _ i0 _ g c (Or.inr b)).trans (y _ j0 _ g ?_ (Or.inr b)).symm
    exact fun n p v l => (d n p v l).symm.trans (c n p v l)
  have u : R i := ⟨i0,e⟩
  have v : R j := (same_support i0 j0 d).mp u
  refine y i i0 j j0 d (Or.inl fun n l b => ?_)
  by_cases q : live n
  · exact d n l b q
  have t := Bool.eq_iff_iff.mp (z n l b)
  apply Bool.eq_iff_iff.mpr
  simpa only [E,if_neg q,decide_eq_true_eq,u,v,true_and,bit] using t

end Return.Circles.Collections

/- Exact classification for an arbitrary prescribed collection.
   The same criterion covers free replacement from a common
   reference and direct pairwise changes using the same list
   of allowed disjoint pairs and preserving exact local counts. -/
open Set Function
namespace Return.Circles.Collections
open Track Rates Ordering Exchange Geometry Placement
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N T : Script} {Q R : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {P : Plan} {s : Finset ℤ}
variable {α : Type} {A : α → Menu}
variable {W : Data} {live : ℕ → Prop}

def suitable (B C : Budget) (A : α → Menu) :=
  (∀ o, Rules (A o)) ∧ countable_trace B C A ∧ on_small_sets C A

def offered (B C R0 : Budget) (K : Mask) (A : α → Menu) :=
  ∃ (M : Script) (N : α → Script) (S : ℕ → Finset ℤ),
    respects B M ∧ primitive B M ∧ frequent M ∧
    (∀ i, proper (B i) (S i) ∧ (S i).card ≤ C i ∧ ∀ t ∈ S i, K i t) ∧
    (∀ o, respects B (N o) ∧ primitive B (N o) ∧ frequent (N o) ∧ visible (N o) = A o) ∧
    (∀ o, (∀ i, swapped (B i) (S i) (M i) (N o i)) ∧ same_decks B R0 M (N o)) ∧
    (∀ o p, (∀ i, swapped (B i) (S i) (N o i) (N p i)) ∧ same_decks B R0 (N o) (N p))

theorem easier (a : offered B C R0 K A) : near B C A := by
  obtain ⟨M,N,S,_,_,_,v,y,z,_⟩ := a
  exact ⟨M,fun o => ⟨N o,(y o).1,within_cost (fun i => (v i).2.1) (z o).1,(y o).2.2.2⟩⟩

theorem conditions_needed (g : grows B) (a : near B C A) : suitable B C A := by
  refine ⟨?_,countable_needed g a,local_needed g a⟩
  obtain ⟨_,p⟩ := a
  intro o
  obtain ⟨N,_,_,e⟩ := p o
  rw [←e]
  exact necessary N

theorem design (d : ∀ i, 0 < B i) (g : grows B) (r : ∃ a, ∀ i, R0 i ≤ a)
    (l : net B K) (a : suitable B C A) : offered B C R0 K A := by
  obtain ⟨h,t,s⟩ := a
  obtain ⟨P,p⟩ := fitting_plan (C:=B) d ⟨g,r,1,0,fun _ _ => by simp⟩ l
  obtain ⟨W,w,y⟩ := assign h t
  choose D live z using y
  let X := fun o => adapt C (D o) (live o)
  let N := fun o => printed P B (X o)
  have fixed0 : possible P B C W (fixed W) := fun _ _ _ _ => rfl
  have possible0 : ∀ o, possible P B C W (X o) := fun o => within d (z o) P
  refine ⟨printed P B (fixed W),N,allowed P B C,wraps P B _,least P B _,every_letter g _ _,
    fun i => ⟨legal (d i) _ _,cost ..,fun _ v => p.2.2 _ _ (sub v)⟩,?_,
    fun o => ⟨fun i => swaps (d i) fixed0 (possible0 o),short_counts _ _ _ _ p.1⟩,
    fun o o' => ⟨fun i => swaps (d i) (possible0 o) (possible0 o'),short_counts _ _ _ _ p.1⟩⟩
  intro o
  refine ⟨wraps P B _,least P B _,every_letter g _ _,funext fun U => funext fun Q => propext ?_⟩
  exact ⟨fun v => account h (z o) w s (necessary_match g v),
    all_requested g (h o) (z o) P⟩

theorem classification (d : ∀ i, 0 < B i) (g : grows B)
    (r : ∃ a, ∀ i, R0 i ≤ a) (l : net B K) :
    offered B C R0 K A ↔ suitable B C A :=
  ⟨fun a => conditions_needed g (easier a),design d g r l⟩

theorem norm (d : ∀ i, 0 < B i) (g : grows B)
    (r : ∃ a, ∀ i, R0 i ≤ a) (l : net B K) :
    near B C A ↔ offered B C R0 K A :=
  ⟨fun h => design d g r l (conditions_needed g h),easier⟩

end Return.Circles.Collections

/- With a vanishing fraction of mutable places the total stock
   across all requested diagrams must be countable. If the
   number of swaps itself tends to infinity, that is sufficient
   even for uncountable collections of different requests. -/
open Set Function
namespace Return.Circles.Collections
open Track Rates Ordering Exchange Geometry Placement
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N T : Script} {Q R : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {P : Plan} {s : Finset ℤ}
variable {α : Type} {A : α → Menu}
variable {W : Data} {live : ℕ → Prop}
open Algebra

def unionFacts (A : α → Menu) := {Q : Fact | ∃ y, A y univ Q}

def sparse (B C : Budget) := ∀ n, ∃ k, ∀ i > k, n*C i < B i

theorem countable_enough (p : (unionFacts A).Countable) (B C : Budget) :
    countable_trace B C A := by
  let V := unionFacts A ∪ {fun _ => True}
  obtain ⟨W,h⟩ := (show V.Countable from p.union (countable_singleton _)).exists_eq_range
    ⟨_,Or.inr (mem_singleton _)⟩
  refine ⟨W,fun y Q a => ?_⟩
  have l : Q ∈ V := Or.inl ⟨y,a⟩
  rw [h] at l
  obtain ⟨j,rfl⟩ := l
  exact ⟨j,0,fun _ _ => Iff.rfl⟩

theorem countable_all (a : sparse B C) (h : countable_trace B C A) :
    (unionFacts A).Countable := by
  obtain ⟨W,u⟩ := h
  have e := countable_iUnion (fun j => small_fibre (germ (W j)))
  apply e.mono
  rintro Q ⟨y,l⟩
  obtain ⟨j,n,c⟩ := u _ _ l
  obtain ⟨k,p⟩ := a n
  exact mem_iUnion.mpr ⟨j,late_index.mpr ⟨k,fun i t => c i (p i t)⟩⟩

theorem local_free (p : ∀ y, Rules (A y)) (z : grows C) : on_small_sets C A := by
  rintro y _ U R Q _ ⟨h,b⟩ _
  obtain ⟨k,w⟩ := z h
  exact (p y).base _ _ ⟨k,False,fun i l => iff_of_false
    (fun a => by have := w i l;have := b i a.1;omega) id⟩

theorem sparse_result (d : ∀ i, 0 < B i) (g : grows B)
    (r : ∃ a, ∀ i, R0 i ≤ a) (l : net B K) (a : sparse B C) (z : grows C) :
    offered B C R0 K A ↔ (∀ y, Rules (A y)) ∧ (unionFacts A).Countable := by
  rw [classification d g r l]
  exact ⟨fun e => ⟨e.1,countable_all a e.2.1⟩,
    fun h => ⟨h.1,countable_enough h.2 B C,local_free h.1 z⟩⟩

theorem many [Countable α] (p : ∀ y, Rules (A y)) : (unionFacts A).Countable := by
  have h := countable_iUnion (fun y => (p y).count univ)
  exact h.mono (fun _ a => mem_iUnion.mpr a)

theorem any_list [Countable α] (d : ∀ i, 0 < B i) (g : grows B)
    (r : ∃ a, ∀ i, R0 i ≤ a) (l : net B K) (z : grows C) (p : ∀ y, Rules (A y)) :
    offered B C R0 K A :=
  design d g r l ⟨p,countable_enough (many p) _ _,local_free p z⟩

end Return.Circles.Collections

/- Just two requests force the absolute number of allowed
   changes to tend to infinity. If this holds, every countable
   list fits, however small the allowed fraction. -/
open Set Function
namespace Return.Circles.Collections
open Track Rates Ordering Exchange Geometry Placement
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N T : Script} {Q R : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {P : Plan} {s : Finset ℤ}
variable {α : Type} {A : α → Menu}
variable {W : Data} {live : ℕ → Prop}

open scoped Classical

noncomputable def announce (Q : Fact) : Script :=
  fun i _ => if Q i then 0 else 1

theorem announced (Q : Fact) : visible (announce Q) {0} Q := by
  refine ⟨{0},0,0,finite_singleton _,Subset.refl _,fun i _ j _ t u e => ?_⟩
  have b := congrFun e ⟨(0,0),⟨by simp,by simp⟩,by simp⟩
  have v : (0 = announce Q i (t+0)) ↔ 0 = announce Q j (u+0) := Iff.of_eq b
  by_cases h : Q i <;> by_cases l : Q j <;> simp [announce,h,l] at *

theorem monochrome (p : visible (announce R) U Q) :
    ∃ k, ∀ i > k, ∀ j > k, (R i ↔ R j) → (Q i ↔ Q j) := by
  obtain ⟨F,r,k,_,_,a⟩ := p
  refine ⟨k,fun i x j y l => a i x j y 0 0 ?_⟩
  funext b
  simp only [reading,announce,l]

theorem obstructed (a : ¬grows C) :
    ∃ A : Bool → Menu, (∀ y, Rules (A y)) ∧ ¬on_small_sets C A := by
  obtain ⟨w,s,y,v⟩ := short_list a
  let R : Fact := fun i => C i ≤ w
  let Q : Fact := fun i => ∃ n, i = s (2*n)
  let A : Bool → Menu := fun t => visible (announce (if t then Q else R))
  refine ⟨A,fun _ => necessary _,fun h => ?_⟩
  have p : visible (announce R) {0} (fun i => R i ∧ Q i) :=
    h false true {0} R Q (announced _) ⟨w,fun _ e => e⟩ (announced _)
  obtain ⟨k,z⟩ := monochrome p
  have l := y.id_le (2*(k+1))
  have d := y.id_le (2*(k+1)+1)
  have b := z (s (2*(k+1))) (by omega) (s (2*(k+1)+1)) (by omega)
    (iff_of_true (v _) (v _))
  obtain ⟨n,e⟩ := (b.mp ⟨v _,k+1,rfl⟩).2
  have := y.injective e
  omega

theorem absolute (d : ∀ i, 0 < B i) (g : grows B)
    (r : ∃ a, ∀ i, R0 i ≤ a) (l : net B K) :
    (∀ A : Bool → Menu, (∀ y, Rules (A y)) → offered B C R0 K A) ↔ grows C := by
  refine ⟨fun p => by_contra fun h => ?_,fun z _ p => any_list d g r l z p⟩
  obtain ⟨A,h,v⟩ := obstructed h
  exact v (local_needed g (easier (p A h)))

theorem two_to_many (d : ∀ i, 0 < B i) (g : grows B)
    (r : ∃ a, ∀ i, R0 i ≤ a) (l : net B K)
    (p : ∀ A : Bool → Menu, (∀ y, Rules (A y)) → near B C A)
    [Countable α] (a : ∀ y, Rules (A y)) : offered B C R0 K A := by
  apply any_list d g r l _ a
  by_contra h
  obtain ⟨A,h,v⟩ := obstructed h
  exact v (local_needed g (p A h))

end Return.Circles.Collections

#print axioms Return.Circles.Collections.sub
#print axioms Return.Circles.Collections.cost
#print axioms Return.Circles.Collections.legal
#print axioms Return.Circles.Collections.swaps
#print axioms Return.Circles.Collections.within
#print axioms Return.Circles.Collections.all_requested
#print axioms Return.Circles.Collections.enough_room
#print axioms Return.Circles.Collections.necessary_match
#print axioms Return.Circles.Collections.small_support
#print axioms Return.Circles.Collections.same_support
#print axioms Return.Circles.Collections.known_support
#print axioms Return.Circles.Collections.account
#print axioms Return.Circles.Collections.easier
#print axioms Return.Circles.Collections.conditions_needed
#print axioms Return.Circles.Collections.design
#print axioms Return.Circles.Collections.classification
#print axioms Return.Circles.Collections.norm
#print axioms Return.Circles.Collections.countable_enough
#print axioms Return.Circles.Collections.countable_all
#print axioms Return.Circles.Collections.local_free
#print axioms Return.Circles.Collections.sparse_result
#print axioms Return.Circles.Collections.many
#print axioms Return.Circles.Collections.any_list
#print axioms Return.Circles.Collections.announced
#print axioms Return.Circles.Collections.monochrome
#print axioms Return.Circles.Collections.obstructed
#print axioms Return.Circles.Collections.absolute
#print axioms Return.Circles.Collections.two_to_many
