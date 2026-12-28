import PermittedSites

/- How hard is a prescribed collection, as opposed to all
   possible diagrams? First allow arbitrary replacements of
   2C entries per row, with a single common reference. -/
open Set Function
namespace Return.Circles.Collections
open Track Rates Ordering Exchange Geometry Placement
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N T : Script} {Q R : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {P : Plan} {s : Finset ℤ}
variable {α : Type} {A : α → Menu}

def changed (B C : Budget) (M N : Script) :=
  ∀ i, ∃ s : Finset ℤ, s.card ≤ 2*C i ∧
    ∀ t, 0 ≤ t → t < (B i:ℤ) → t ∉ s → M i t = N i t

def near (B C : Budget) (A : α → Menu) :=
  ∃ M, ∀ y, ∃ N, respects B N ∧ changed B C M N ∧ visible N = A y

theorem within_cost {S : ℕ → Finset ℤ} (p : ∀ i, (S i).card ≤ C i)
    (h : ∀ i, swapped (B i) (S i) (M i) (N i)) : changed B C M N := by
  intro i
  let t := (S i).image (fun z => z+1)
  have c : (S i ∪ t).card ≤ 2*C i := by
    have := Finset.card_union_le (S i) t
    have l : t.card ≤ (S i).card := Finset.card_image_le
    have := p i
    omega
  refine ⟨_,c,fun x y v e => (h i).2 x y v (fun l => e (Finset.mem_union_left _ l)) ?_⟩
  intro u
  exact e (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨_,u,show x-1+1=x by omega⟩))

theorem saves (h : changed B C M N) (i : ℕ) : retains (B i) (C i) (M i) (N i) := by
  obtain ⟨s,v,c⟩ := h i
  exact ⟨s,v,fun x y l p t => ⟨x,fun z a d => c _ (by omega) (by omega) (t _ a d)⟩⟩

def agreesOff (B C : Budget) (n : ℕ) (Q R : Fact) :=
  ∀ i, n*C i < B i → (Q i ↔ R i)

def countable_trace (B C : Budget) (A : α → Menu) :=
  ∃ W : ℕ → Fact, ∀ y Q, A y univ Q → ∃ j n, agreesOff B C n Q (W j)

def prediction (B C : Budget) (M : Script) : Record → Fact
  | (f,r,k,I,W),i => if i ≤ k then i ∈ I else yesTest (B i) (C i) M f r i W

theorem usually (a : grows B) (h : changed B C M N) (p : visible N U Q) :
    ∃ e n, agreesOff B C n Q (prediction B C M e) := by
  classical
  obtain ⟨F,r,k,V,y,_,u⟩ := table_iff.mpr p
  obtain ⟨f,v⟩ : ∃ f : Finset ℕ, (↑f : Set ℕ) = F := ⟨_,y.coe_toFinset⟩
  subst F
  obtain ⟨W,l⟩ := list_all V
  obtain ⟨b,m⟩ := a (2*r+1)
  let k' := max k b
  refine ⟨(f,r,k',(Finset.range (k'+1)).filter Q,W),(2*r+1)*5,fun i e => ?_⟩
  by_cases d : i ≤ k'
  · simp [prediction,d,Nat.lt_succ_iff]
  have ok : ∀ t, copy N f r i t ∈ W ↔ Q i := by
    intro t
    rw [←copy_eq,l]
    exact u _ (by dsimp [k'] at d;omega) _
  simp only [prediction,if_neg d]
  apply (reflects (saves h i) _ ok).symm
  by_cases z : C i = 0
  · have := m i (by dsimp [k'] at d;omega)
    rw [z];simp;omega
  rw [mul_comm]
  rw [mul_assoc] at e
  exact (Nat.mul_le_mul_left _ (by omega : 4*C i+1 ≤ 5*C i)).trans e.le

theorem countable_needed (a : grows B) (h : near B C A) : countable_trace B C A := by
  obtain ⟨M,p⟩ := h
  refine ⟨fun j => prediction B C M ((Denumerable.eqv Record).symm j),fun y Q w => ?_⟩
  obtain ⟨N,_,v,u⟩ := p y
  rw [←u] at w
  obtain ⟨e,n,z⟩ := usually a v w
  exact ⟨Denumerable.eqv Record e,n,by simpa only [Equiv.symm_apply_apply] using z⟩

end Return.Circles.Collections

/- Once a group identifies a set of rows on which there are
   only boundedly many available edits, the group's readings
   on that set cannot vary from design to design. -/
open Set Function
namespace Return.Circles.Collections
open Track Rates Ordering Exchange Geometry Placement
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N T : Script} {Q R : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {P : Plan} {s : Finset ℤ}
variable {α : Type} {A : α → Menu}

def bounded_on (C : Budget) (R : Fact) := ∃ h, ∀ i, R i → C i ≤ h

def on_small_sets (C : Budget) (A : α → Menu) :=
  ∀ y z U R Q, A y U R → bounded_on C R → A z U Q → A y U (fun i => R i ∧ Q i)

theorem relative_offsets (p : respects B N) (q : respects B T)
    (a : changed B C M N) (l : changed B C M T) (i : ℕ) (t : ℤ) :
    ∃ s : Finset ℤ, s.card ≤ 4*C i ∧
      ∀ v, 0 ≤ v → v < (B i:ℤ) → v ∉ s → N i (t+v) = T i (t+v) := by
  obtain ⟨u,cu,h⟩ := a i
  obtain ⟨w,cw,g⟩ := l i
  let f := fun z => (z-t)%(B i:ℤ)
  refine ⟨(u ∪ w).image f,Finset.card_image_le.trans (by have := Finset.card_union_le u w;omega),
    fun v b d e => ?_⟩
  let y := (t+v)%(B i:ℤ)
  have r : 0 < (B i:ℤ) := by omega
  have m := Int.emod_nonneg (t+v) r.ne'
  have j := Int.emod_lt_of_pos (t+v) r
  have k : f y = v := by
    dsimp [f,y]
    conv => rhs;rw [←Int.emod_eq_of_lt b d]
    apply (Int.emod_add_cancel_right t).mp
    rw [sub_add_cancel,Int.emod_emod,add_comm v]
  have z : y ∉ u ∪ w := fun s0 => e (Finset.mem_image.mpr ⟨y,s0,k⟩)
  rw [←cycle_entry p i,←cycle_entry q i]
  exact (h _ m j (fun v0 => z (Finset.mem_union_left _ v0))).symm.trans
    (g _ m j (fun v0 => z (Finset.mem_union_right _ v0)))

def bound (w r : ℕ) := (8*w+1)*(2*r+1)

theorem untouched_views (p : respects B N) (q : respects B T)
    (a : changed B C M N) (l : changed B C M T)
    (h : C i ≤ w) (g : C j ≤ w) (b1 : bound w r ≤ B i) (b2 : bound w r ≤ B j)
    (e : reading N F (bound w r) i t = reading N F (bound w r) j u) :
    ∃ x y, reading T F r i x = reading T F r j y := by
  obtain ⟨s,cs,v⟩ := relative_offsets p q a l i t
  obtain ⟨z,cz,d⟩ := relative_offsets p q a l j u
  have f : (s ∪ z).card+1 ≤ 8*w+1 := by have := Finset.card_union_le s z;omega
  obtain ⟨x,m,n,o⟩ := gap_in (b:=bound w r) (m:=2*r) (Nat.mul_le_mul_right _ f)
  refine ⟨t+(x+r),u+(x+r),?_⟩
  funext b
  have v1 : -(r:ℤ) ≤ b.val.1 := b.property.1.1
  have v2 : b.val.1 ≤ (r:ℤ) := b.property.1.2
  have v3 := o (r+b.val.1) (by omega) (by omega)
  unfold reading
  rw [add_assoc t,add_assoc u,add_assoc x,←v _ (by omega) (by omega)
      (fun h0 => v3 (Finset.mem_union_left _ h0)),←d _ (by omega) (by omega)
      (fun h0 => v3 (Finset.mem_union_right _ h0))]
  exact congrFun e ⟨(x+(r+b.val.1),b.val.2),⟨by omega,by omega⟩,b.property.2⟩

theorem in_part (g : grows B) (p : respects B N) (q : respects B T)
    (a : changed B C M N) (l : changed B C M T)
    (u : visible N U R) (s : bounded_on C R) (y : visible T U Q) :
    visible N U (fun i => R i ∧ Q i) := by
  obtain ⟨F,r,k,f,b,v⟩ := u
  obtain ⟨H,m,j,h,c,e⟩ := y
  obtain ⟨w,d⟩ := s
  obtain ⟨z,t⟩ := g (bound w m)
  refine ⟨F ∪ H,max r (bound w m),max k (max j z),f.union h,union_subset b c,
    fun i i0 a0 a1 x y u0 => ?_⟩
  have r0 := v i (by omega) a0 (by omega) _ _
    (less_reading u0 (subset_union_left ..) (le_max_left ..))
  by_cases i1 : R i
  · have q1 := t i (by omega)
    have q2 := t a0 (by omega)
    obtain ⟨_,_,l1⟩ := untouched_views p q a l (d _ i1) (d _ (r0.mp i1)) (by omega) (by omega)
      (less_reading u0 (subset_union_right ..) (le_max_right ..))
    exact and_congr r0 (e _ (by omega) _ (by omega) _ _ l1)
  simp [i1,mt r0.mpr i1]

theorem local_needed (g : grows B) (p : near B C A) : on_small_sets C A := by
  obtain ⟨M,p⟩ := p
  intro y z U R Q u v s
  obtain ⟨N,d,h,e⟩ := p y
  obtain ⟨T,a,b,l⟩ := p z
  rw [←l] at s
  rw [←e] at u ⊢
  exact in_part g d a h b u v s

end Return.Circles.Collections

/- A slot n has a baseline answer from an actual request.
   It may change on the whole of a row only when the
   budget there is at least 1/(n+1) of the row length. -/
open Set Function
namespace Return.Circles.Collections
open Track Rates Ordering Exchange Geometry Placement
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N T : Script} {Q R : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {P : Plan} {s : Finset ℤ}
variable {α : Type} {A : α → Menu}
variable {W : Data} {live : ℕ → Prop}

def proper_source (A : α → Menu) (W : Data) :=
  ∀ n, (∃ y, A y (↑(subject n) : Set ℕ) (bit W n)) ∨ simple (bit W n)

structure Request (B C : Budget) (W : Data) (L : Menu) (D : Data) (live : ℕ → Prop) : Prop where
  match_outside : ∀ n, agreesOff B C (n+1) (bit D n) (bit W n)
  inactive : ∀ n, ¬ live n → D n = W n
  correct : ∀ n, live n → L (↑(subject n) : Set ℕ) (bit D n)
  full : ∀ f : Finset ℕ, ∀ Q, L (↑f : Set ℕ) Q →
    ∃ n, subject n = f ∧ live n ∧ bit D n = Q

def recordNo (n : ℕ) := (Nat.unpair (challenge n)).1
def scale (n : ℕ) := (Nat.unpair (Nat.unpair (challenge n)).2).1
def slotNo (n : ℕ) := (Nat.unpair (Nat.unpair (challenge n)).2).2

def qualifies (B C : Budget) (A : α → Menu) (Z : ℕ → Fact) (n : ℕ) (Q : Fact) :=
  (∃ y, A y (↑(subject n) : Set ℕ) Q) ∧ agreesOff B C (scale n) Q (Z (recordNo n))

theorem choose_source (B C : Budget) (A : α → Menu) (Z : ℕ → Fact) :
    ∃ W, proper_source A W ∧
      ∀ n Q, qualifies B C A Z n Q → agreesOff B C (n+1) Q (bit W n) := by
  classical
  have h : ∀ n, ∃ R, (qualifies B C A Z n R ∨ simple R) ∧
      ((∃ Q, qualifies B C A Z n Q) → qualifies B C A Z n R) := by
    intro n
    by_cases v : ∃ Q, qualifies B C A Z n Q
    · obtain ⟨Q,p⟩ := v
      exact ⟨Q,Or.inl p,fun _ => p⟩
    exact ⟨fun _ => False,Or.inr ⟨0,False,fun _ _ => Iff.rfl⟩,fun y => (v y).elim⟩
  choose R v k using h
  let W : Data := fun n i => decide (R n i)
  have e : ∀ n, bit W n = R n := fun n => by funext i;simp [W,bit]
  refine ⟨W,fun n => ?_,fun n Q p => ?_⟩
  · rw [e]
    exact (v n).imp (fun a => a.1) id
  rw [e]
  have a := (k n ⟨Q,p⟩).2
  have l : scale n ≤ n+1 := by
    unfold scale challenge
    have y : ∀ t : ℕ, (Nat.unpair t).1 ≤ t ∧ (Nat.unpair t).2 ≤ t := by
      intro t
      obtain ⟨u,v,h⟩ : ∃ u v, Nat.pair u v = t :=
        ⟨_,_,Nat.pair_unpair t⟩
      rw [←h,Nat.unpair_pair]
      exact ⟨Nat.left_le_pair _ _,Nat.right_le_pair _ _⟩
    exact (y _).1.trans ((y _).2.trans ((y _).2.trans (Nat.le_succ _)))
  intro i b
  have z := (Nat.mul_le_mul_right (C i) l).trans_lt b
  exact (p.2 i z).trans (a i z).symm

theorem assign (v : ∀ y, Rules (A y)) (a : countable_trace B C A) :
    ∃ W, proper_source A W ∧ ∀ y, ∃ D live, Request B C W (A y) D live := by
  classical
  obtain ⟨Z,g⟩ := a
  obtain ⟨W,w,h⟩ := choose_source B C A Z
  refine ⟨W,w,fun y => ?_⟩
  obtain ⟨E,u⟩ := can_list (v y)
  let live := fun n => subject (slotNo n) = subject n ∧
    agreesOff B C (n+1) (bit E (slotNo n)) (bit W n)
  let D : Data := fun n => if live n then E (slotNo n) else W n
  have b : ∀ n, live n → bit D n = bit E (slotNo n) := by
    intro n p
    funext i
    simp only [D,bit,if_pos p]
  refine ⟨D,live,?_⟩
  constructor
  · intro n
    by_cases p : live n
    · rw [b n p]
      exact p.2
    exact fun _ _ => by simp only [bit,D,if_neg p]
  · intro n p
    exact if_neg p
  · intro n p
    rw [b n p,←p.1]
    exact u.1 _
  intro f Q p
  obtain ⟨j,l,c⟩ := u.2 f Q p
  obtain ⟨z,d,t⟩ := g y Q ((v y).more (subset_univ _) Q p)
  let n := Nat.pair (name f) (Nat.pair z (Nat.pair d j))
  have b1 : subject n = f := by simp [subject,n]
  have b2 : slotNo n = j := by simp [slotNo,challenge,n]
  have w1 : qualifies B C A Z n Q := by
    unfold qualifies
    rw [b1,show recordNo n = z by simp [n,recordNo,challenge],
      show scale n = d by simp [n,scale,challenge]]
    exact ⟨⟨y,p⟩,t⟩
  have b3 : live n := by
    dsimp only [live]
    rw [b1,b2,c]
    exact ⟨l,h _ _ w1⟩
  exact ⟨n,b1,b3,by rw [b n b3,b2,c]⟩

end Return.Circles.Collections

/- Two reserves of slots, each costing at most half the budget.
   The first quarter of C tiles on each side may be touched.
   Outside this prefix, only sufficiently infrequent addresses
   are allowed to change. -/
open Set Function
namespace Return.Circles.Collections
open Track Rates Ordering Exchange Geometry Placement
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N T : Script} {Q R : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {P : Plan} {s : Finset ℤ}
variable {α : Type} {A : α → Menu}
variable {W : Data} {live : ℕ → Prop}

theorem jump_bound (m : ℕ) : (m:ℤ)+1 ≤ jump m := by
  induction m with
  | zero => simp [jump]
  | succ n ih => rw [jump];omega

theorem multiple (p : pulse n x) (l : m ≤ n) : ∃ y, x = jump m*y := by
  induction m generalizing x n with
  | zero => exact ⟨x,by simp [jump]⟩
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pulse] at p
      obtain ⟨y,b⟩ := ih p.2 (by omega)
      exact ⟨y,by rw [jump,mul_assoc,←b];omega⟩

def cutoff (b k : ℕ) := (b-1)/k

theorem high (d : 0 < b) (a : valid P b x) (c : b ≤ (task x+1)*k) :
    ∃ y, 1 ≤ y ∧ 4*y ≤ (k:ℤ) ∧ x = jump (cutoff b k)*y := by
  have z : 0 < k := Nat.pos_of_ne_zero (by intro g;rw [g,mul_zero] at c;omega)
  have h : cutoff b k < task x+1 :=
    (Nat.div_lt_iff_lt_mul z).mpr (by omega)
  have l : b ≤ (cutoff b k+1)*k := by
    have e : b-1 < (cutoff b k+1)*k :=
      (Nat.div_lt_iff_lt_mul z).mp (Nat.lt_succ_self (cutoff b k))
    omega
  have l1 := Nat.cast_le (α:=ℤ) |>.mpr l
  push_cast at l1
  have l2 := l1.trans (Int.mul_le_mul_of_nonneg_right (jump_bound _) (Int.ofNat_nonneg k))
  have x1 := a.1
  obtain ⟨n,p⟩ := has_rank (by omega : x ≠ 0)
  have j := (clock_correct _).trans (reads p)
  obtain ⟨y,rfl⟩ := multiple p (show cutoff b k ≤ n by unfold task at h;omega)
  have p1 := positive (cutoff b k)
  have r : 0 < y := by
    by_contra u
    have := Int.mul_nonpos_of_nonneg_of_nonpos p1.le (le_of_not_gt u)
    omega
  refine ⟨y,r,?_,rfl⟩
  apply Int.le_of_mul_le_mul_left _ p1
  have v := sizes P d
  have w := Int.mul_le_mul_of_nonneg_left a.2 (by omega : 0 ≤ P.q)
  have f := Int.mul_le_mul_of_nonneg_right (by have := P.wide;omega : 2 ≤ P.q)
    (show 0 ≤ jump (cutoff b k)*y by omega)
  change _ ≤ half P b at w
  rw [mul_left_comm]
  omega

def reserve (k : ℕ) := Finset.Ico (1:ℤ) ((k:ℤ)/4+1)

theorem in_reserve : x ∈ reserve k ↔ 1 ≤ x ∧ 4*x ≤ (k:ℤ) := by
  rw [reserve,Finset.mem_Ico]
  omega

def eligible (b k : ℕ) :=
  reserve k ∪ (reserve k).image (fun y => jump (cutoff b k)*y)

theorem takes (d : 0 < b) (a : valid P b x)
    (c : 4*x ≤ (k:ℤ) ∨ b ≤ (task x+1)*k) : x ∈ eligible b k := by
  rcases c with c|c
  · exact Finset.mem_union_left _ (in_reserve.mpr ⟨a.1,c⟩)
  obtain ⟨y,l,u,v⟩ := high d a c
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,in_reserve.mpr ⟨l,u⟩,v.symm⟩)

theorem cheap (b k : ℕ) : 2*(eligible b k).card ≤ k := by
  have w : 4*(reserve k).card ≤ k := by
    rw [reserve,Int.card_Ico,add_sub_cancel_right]
    have := Int.toNat_of_nonneg (by omega : 0 ≤ (k:ℤ)/4)
    omega
  have z : (eligible b k).card ≤ (reserve k).card + (reserve k).card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _)
  omega

end Return.Circles.Collections

#print axioms Return.Circles.Collections.within_cost
#print axioms Return.Circles.Collections.saves
#print axioms Return.Circles.Collections.usually
#print axioms Return.Circles.Collections.countable_needed
#print axioms Return.Circles.Collections.relative_offsets
#print axioms Return.Circles.Collections.untouched_views
#print axioms Return.Circles.Collections.in_part
#print axioms Return.Circles.Collections.local_needed
#print axioms Return.Circles.Collections.choose_source
#print axioms Return.Circles.Collections.assign
#print axioms Return.Circles.Collections.jump_bound
#print axioms Return.Circles.Collections.multiple
#print axioms Return.Circles.Collections.high
#print axioms Return.Circles.Collections.in_reserve
#print axioms Return.Circles.Collections.takes
#print axioms Return.Circles.Collections.cheap
