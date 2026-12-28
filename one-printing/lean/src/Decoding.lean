import CircularWords

/- The common window argument. Labels depend on the intended
   group and the slow tag, without consulting the answers.
   When the slow tag is F any visible mark must correspond
   to a request from a subset of F. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}

theorem at_member (f : access F (task x)) : driver i x ∈ F := by
  rw [driver,dif_pos f.1]
  exact f.2 (Controls.on_label _ _)

theorem disclosed_here (h : i ∉ F) (y : driver i x ∈ F)
    (s : F.Finite) (w : ticket x = s.toFinset) (l : F ⊆ U) :
    access U (task x) ∧ ∀ j, driver i x = driver j x := by
  unfold driver at y ⊢
  split at y
  · rename_i a
    refine ⟨⟨a,fun j b => l ?_⟩,fun j => by rw [dif_pos a,dif_pos a]⟩
    have e := s.mem_toFinset.mpr y
    rw [←w] at e
    apply s.mem_toFinset.mp
    rw [←w]
    by_contra d
    exact Controls.picks_outside ⟨_,a⟩ _ j b d e
  exact (h y).elim

theorem compare (g : 7 ≤ q) (s : F.Finite) (l : F ⊆ U)
    (a : i ∉ F) (b : j ∉ F) (c : 0 < t/q) (u : q*(t/q+1) ≤ (B i:ℤ))
    (v : q*(t/q+1) ≤ (B j:ℤ)) (d : ticket (t/q) = s.toFinset)
    (z : task (t/q) < m) (e : agree D U m i j) (k0 : k ∈ F) :
    k = word q (B i) D i t ↔ k = word q (B j) D j t := by
  have w := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ t/q+1) (by omega : 0 ≤ q)
  rw [mul_one] at w
  simp only [word,if_neg (by omega : ¬(B i:ℤ) < q),if_neg (by omega : ¬(B j:ℤ) < q),
    u,v,true_and,letter,if_neg c.ne']
  have ai : k ≠ i := fun r => a (r ▸ k0)
  have bj : k ≠ j := fun r => b (r ▸ k0)
  have changeSlot : access U (task (t/q)) → slot q D i (t/q) = slot q D j (t/q) := by
    intro p
    unfold slot
    rw [e _ z p]
  constructor
  · split
    · intro hh
      have y := disclosed_here a (hh ▸ k0 : driver i (t/q) ∈ F) s d l
      rw [← changeSlot y.1,if_pos (by assumption)]
      exact hh.trans (y.2 j)
    exact fun r => (ai r).elim
  intro hh
  split at hh
  · have y := disclosed_here b (hh ▸ k0 : driver j (t/q) ∈ F) s d l
    rw [changeSlot y.1,if_pos (by assumption)]
    exact hh.trans (y.2 i)
  exact (bj hh).elim

theorem near (g : 7 ≤ q) (h : -(r:ℤ) ≤ y) (k : y ≤ r) (x : ℤ) :
    around x r ((q*x+y)/q) := by
  have p : 0 < q := by omega
  have e := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ q) (Int.ofNat_nonneg r)
  rw [one_mul] at e
  have a := Int.ediv_le_ediv p (show q*(-(r:ℤ)) ≤ y by rw [mul_neg];omega)
  rw [Int.mul_ediv_cancel_left _ p.ne'] at a
  have b := (Int.ediv_le_ediv p k).trans (Int.ediv_le_self q (Int.ofNat_nonneg _))
  unfold around
  rw [add_comm (q*x),Int.add_mul_ediv_left _ _ p.ne'];omega

end Return.Circles.Ordering

/- Every sufficiently long cycle contains the same start where
   F sees only the authorised inputs of bounded address. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}

theorem inside (g : 7 ≤ q) (h : 0 < t/q) (k : t+q < p) :
    t%p=t ∧ q*(t/q+1) ≤ p := by
  have e := Int.ediv_add_emod t q
  have f := Int.emod_nonneg t (by omega : q ≠ 0)
  have o := Int.mul_nonneg (by omega : 0 ≤ q) h.le
  rw [mul_add,mul_one]
  exact ⟨Int.emod_eq_of_lt (by omega) (by omega),by omega⟩

theorem shared (g : 7 ≤ q) (h : grows B) (s : F.Finite) (l : F ⊆ U) (r : ℕ) :
    ∃ (k : ℕ) (t : ℤ), ∀ D : Data, ∀ i > k, ∀ j > k, agree D U (2*r+1) i j →
      reading (write q B D) F r i t = reading (write q B D) F r j t := by
  obtain ⟨x,w⟩ := corridor s.toFinset (r+1) r
  obtain ⟨b,c⟩ := h (q*x+r+q)
  obtain ⟨k,v⟩ := no_late s
  refine ⟨max b k,q*x,fun D i d j f e => ?_⟩
  funext z
  have m : -(r:ℤ) ≤ z.val.1 := z.property.1.1
  have n : z.val.1 ≤ r := z.property.1.2
  obtain ⟨y,p,a⟩ := w _ (near g m n x)
  have u : 0 < (q*x+z.val.1)/q := by omega
  have l1 := c i (by omega)
  have l2 := c j (by omega)
  obtain ⟨h1,h2⟩ := inside g u (by omega : q*x+z.val.1+q < (B i:ℤ))
  obtain ⟨h3,h4⟩ := inside g u (by omega : q*x+z.val.1+q < (B j:ℤ))
  apply propext
  unfold reading write
  rw [h1,h3]
  exact compare g s l (v _ (by omega)) (v _ (by omega)) u h2 h4
    (by rw [ticket_correct,p]) (by unfold task;rw [clock_correct];omega) e z.property.2

theorem exclusive (g : 7 ≤ q) (h : grows B) (p : visible (write q B D) U Q) :
    licensed D U Q := by
  obtain ⟨F,r,k,f,l,d⟩ := p
  obtain ⟨m,t,w⟩ := shared g h f l r
  exact ⟨2*r+1,max m k,fun i y j z e =>
    d _ (by omega) _ (by omega) _ _ (w _ _ (by omega) _ (by omega) e)⟩

end Return.Circles.Ordering

/- A distance congruent to one modulo q can be made only
   from the first of the three slots to the second. The two
   ranks therefore have opposite parity. Their difference
   in block indices recovers the input address at the left. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}

def gap (q : ℤ) (n : ℕ) := q*jump (2*n)+3

theorem nonzero (g : 7 ≤ q) (n : ℕ) : 0 < gap q n := by
  have w := Int.mul_pos (by omega : 0 < q) (positive (2*n))
  unfold gap;omega

def dot (q : ℤ) (D : Data) (i : ℕ) (t : ℤ) :=
  t/q ≠ 0 ∧ t%q = slot q D i (t/q)

theorem paper_dot (h : q ≤ (b:ℤ)) (a : i ∉ F) (c : seal i b ∉ F)
    (v : word q b D i t ∈ F) : dot q D i t := by
  rw [word,if_neg (not_lt.mpr h)] at v
  split at v
  · rename_i y
    exact ⟨fun s => c (by simpa [letter,s] using v),y.2⟩
  exact (a v).elim

theorem indices (g : 7 ≤ q) (z : dot q D i t) (n : ℕ) :
    (t+gap q n)/q = t/q+jump (2*n) ∧ (t+gap q n)%q=t%q+3 := by
  have a := choice q D i (t/q)
  have b := z.2
  have e := Int.ediv_add_emod t q
  have w := split_at (by omega : 0 ≤ t%q+3) (by omega : t%q+3 < q)
    (t/q+jump (2*n))
  rw [show q*(t/q+jump (2*n))+(t%q+3) = t+gap q n by rw [mul_add];unfold gap;omega] at w
  exact w

theorem address (g : 7 ≤ q) (z : dot q D i t) (a : dot q D i (t+gap q n)) :
    bit D n i := by
  obtain ⟨h,y⟩ := indices g z n
  have e := z.2
  have v := a.2
  have f : D (task (t/q)) i = true ∧ clock (t/q)%2 = 0 ∧
      clock ((t+gap q n)/q)%2 = 1 := by
    unfold slot at e v
    split at e <;> split at v <;> try exact ⟨by assumption,by omega,by omega⟩
    all_goals omega
  obtain ⟨_,j⟩ := has_rank z.1
  obtain ⟨_,k⟩ := has_rank a.1
  have p : pulse (2*task (t/q)) (t/q) := by
    rw [show 2*task (t/q) = clock (t/q) by unfold task;omega,clock_correct,reads j];exact j
  have m : pulse (2*task ((t+gap q n)/q)+1) ((t+gap q n)/q) := by
    rw [show 2*task ((t+gap q n)/q)+1=clock ((t+gap q n)/q) by unfold task;omega,
      clock_correct,reads k];exact k
  rw [h] at m
  rw [←identified p m]
  exact f.1

end Return.Circles.Ordering

/- Two disjoint pairs prevent a pair crossing the join from
   causing a false report. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}

def twice (d : ℤ) (w : Picture F r) :=
  ∃ u v, u+d < v ∧ signal w u ∧ signal w (u+d) ∧
    signal w v ∧ signal w (v+d)

theorem unbroken (g : 7 ≤ q) (h : q ≤ (B i:ℤ)) (a : i ∉ F) (c : seal i (B i) ∉ F)
    (l : write q B D i t ∈ F) (s : write q B D i (t+gap q n) ∈ F)
    (e : (t+gap q n)%(B i:ℤ) = t%(B i:ℤ)+gap q n) : bit D n i := by
  have x := paper_dot h a c l
  have y := paper_dot h a c s
  rw [e] at y
  exact address g x y

theorem truthful (g : 7 ≤ q) (h : q ≤ (B i:ℤ)) (a : i ∉ F) (c : seal i (B i) ∉ F)
    (d : 2*(r:ℤ) < (B i:ℤ))
    (e : twice (gap q n) (reading (write q B D) F r i t)) : bit D n i := by
  obtain ⟨u,v,w,s,l,o,m⟩ := e
  obtain ⟨x,_,p⟩ := signals.mp s
  obtain ⟨_,_,b⟩ := signals.mp l
  obtain ⟨_,_,y⟩ := signals.mp o
  obtain ⟨_,z,f⟩ := signals.mp m
  rw [←add_assoc] at b f
  rcases one_intact (nonzero g n) (by omega : t+u+gap q n < t+v)
      (by omega : t+v+gap q n-(t+u) < (B i:ℤ)) with k|k
  · exact unbroken g h a c p b k
  exact unbroken g h a c y f k

def reach (q : ℤ) (n : ℕ) := q*(2+jump (2*n)+delay (2*n+1))

theorem room (g : 7 ≤ q) (n : ℕ) : q ≤ reach q n := by
  have w := positive (2*n)
  have a := Int.mul_le_mul_of_nonneg_left
    (by omega : (1:ℤ) ≤ 2+jump (2*n)+delay (2*n+1)) (by omega : 0 ≤ q)
  rwa [mul_one] at a

theorem ready (g : 7 ≤ q) (a : 0 ≤ l) (n : ℕ) :
    ∃ x y, l ≤ q*x ∧ q*(y+1) ≤ l+reach q n ∧
      y = x+jump (2*n) ∧ pulse (2*n) x ∧ pulse (2*n+1) y := by
  obtain ⟨y,b,c,d⟩ := appears (2*n+1) (l/q+1+jump (2*n))
  have w := (above d (show 2*n<2*n+1 by omega)).2
  have u := digits (by omega : 0<q) a
  have v := Int.ediv_add_emod l q
  have e := Int.mul_le_mul_of_nonneg_left
    (by omega : l/q+1 ≤ y-jump (2*n)) (by omega : 0 ≤ q)
  rw [mul_add,mul_one] at e
  have f := Int.mul_le_mul_of_nonneg_left
    (by omega : y+1 ≤ l/q+(2+jump (2*n)+delay (2*n+1))) (by omega : 0 ≤ q)
  rw [mul_add q (l/q)] at f
  exact ⟨_,y,by omega,by unfold reach;omega,by omega,w,d⟩

end Return.Circles.Ordering

/- True answers give a visible pair within every prescribed
   interval of sufficient length. Use complete blocks only. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}

theorem seen (g : 7 ≤ q) (h : q ≤ (b:ℤ)) (a : q*(x+1) ≤ (b:ℤ))
    (z : x ≠ 0) (f : access F (task x)) (D : Data) (i : ℕ) :
    word q b D i (q*x+slot q D i x) ∈ F := by
  rw [land g D i h a,letter,if_neg z]
  exact at_member f

theorem marks (g : 7 ≤ q) (a : 0 ≤ l) (h : l+reach q n ≤ (b:ℤ))
    (f : access F n) (d : bit D n i) :
    ∃ u, l ≤ u ∧ u+gap q n < l+reach q n ∧
      word q b D i u ∈ F ∧ word q b D i (u+gap q n) ∈ F := by
  obtain ⟨x,y,c,e,w,k,v⟩ := ready g a n
  have p : clock x = 2*n := (clock_correct _).trans (reads k)
  have o : clock y = 2*n+1 := (clock_correct _).trans (reads v)
  have r1 : task x = n := by unfold task;omega
  have r2 : task y = n := by unfold task;omega
  have r3 : D n i = true := d
  have l1 : slot q D i x = q-7 := by unfold slot;rw [r1,r3,if_pos rfl,p];omega
  have l2 : slot q D i y = q-4 := by unfold slot;rw [r2,r3,if_pos rfl,o];omega
  have j := positive (2*n)
  have r := room g n
  have b1 := Int.mul_le_mul_of_nonneg_left (by omega : x+1 ≤ y+1) (by omega : 0 ≤ q)
  have m := seen g (by omega : q ≤ (b:ℤ)) (by omega : q*(x+1) ≤ (b:ℤ))
    (positive_rank k) (by rwa [r1]) D i
  have z := seen g (by omega : q ≤ (b:ℤ)) (by omega : q*(y+1) ≤ (b:ℤ))
    (positive_rank v) (by rwa [r2]) D i
  have u : q*x+slot q D i x+gap q n = q*y+slot q D i y := by
    rw [l1,l2,w,mul_add];unfold gap;omega
  refine ⟨_,by omega,?_,m,u.symm ▸ z⟩
  rw [u,l2]
  rw [mul_add,mul_one] at e
  omega

def radius (q : ℤ) (n : ℕ) := (2*reach q n).toNat

theorem size (g : 7 ≤ q) (n : ℕ) : (radius q n:ℤ) = 2*reach q n :=
  Int.toNat_of_nonneg (by have := room g n;omega)

theorem two_in_line (g : 7 ≤ q) (a : 0 ≤ l) (h : l+radius q n ≤ (b:ℤ))
    (f : access F n) (d : bit D n i) :
    ∃ u v, l ≤ u ∧ u+gap q n < v ∧ v+gap q n < l+radius q n ∧
      word q b D i u ∈ F ∧ word q b D i (u+gap q n) ∈ F ∧
      word q b D i v ∈ F ∧ word q b D i (v+gap q n) ∈ F := by
  have p := room g n
  have e := size g n
  obtain ⟨u,y,c,z⟩ := marks g a (by omega : l+reach q n ≤ (b:ℤ)) f d
  obtain ⟨v,x,k,w⟩ := marks g (by omega : 0 ≤ l+reach q n)
    (by omega : l+reach q n+reach q n ≤ (b:ℤ)) f d
  exact ⟨u,v,y,by omega,by omega,z.1,z.2,w⟩

end Return.Circles.Ordering

/- Read from an arbitrary phase. The offsets need only reach
   radius q n in each direction, even at the join. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}

theorem transfer (g : 0 ≤ x) (h : x < (B i:ℤ)) (v : word q (B i) D i x ∈ F)
    (e : t%(B i:ℤ)+u=x) (k : -(r:ℤ) ≤ u) (l : u ≤ r) :
    signal (reading (write q B D) F r i t) u := by
  apply signals.mpr
  refine ⟨k,l,?_⟩
  unfold write
  rw [reduce_offset t u (by omega) (by omega),e]
  exact v

theorem reads_out (g : 7 ≤ q) (h : 2*(radius q n:ℤ) < (B i:ℤ))
    (f : access F n) (d : bit D n i) (t : ℤ) :
    twice (gap q n) (reading (write q B D) F (radius q n) i t) := by
  let r := radius q n
  let s := t%(B i:ℤ)
  have a : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have b : s < (B i:ℤ) := Int.emod_lt_of_pos _ (by omega)
  let c := if s < r then s else s-r
  have m : 0 ≤ c ∧ c+r ≤ (B i:ℤ) ∧ s-r ≤ c ∧ c ≤ s := by
    dsimp only [c,r];split <;> omega
  obtain ⟨u,v,l,y,z,j,k,p,w⟩ := two_in_line g m.1 m.2.1 f d
  have e := nonzero g n
  exact ⟨u-s,v-s,by omega,
    transfer (by omega) (by omega) j (by dsimp only [s];omega) (by omega) (by omega),
    transfer (by omega) (by omega) k (by dsimp only [s];omega) (by omega) (by omega),
    transfer (by omega) (by omega) p (by dsimp only [s];omega) (by omega) (by omega),
    transfer (by omega) (by omega) w (by dsimp only [s];omega) (by omega) (by omega)⟩

theorem readable (g : 7 ≤ q) (h : grows B) (D : Data) (p : access U n) :
    visible (write q B D) U (bit D n) := by
  obtain ⟨b,d⟩ := h (2*(radius q n:ℤ))
  obtain ⟨k,y⟩ := no_late (subject n).finite_toSet
  apply table_iff.mp
  refine ⟨_,radius q n,max b k,twice (gap q n),(subject n).finite_toSet,p.2,fun i e t => ?_⟩
  have l := d i (by omega)
  have w := room g n
  have a := size g n
  have z := reserved i (B i)
  exact ⟨truthful g (by omega) (y _ (by omega)) (y _ (by omega)) l,
    fun v => reads_out g l ⟨p.1,Subset.refl _⟩ v t⟩

theorem answers (g : 7 ≤ q) (h : grows B) (D : Data) (U : Set ℕ) (Q : Fact) :
    visible (write q B D) U Q ↔ licensed D U Q :=
  ⟨exclusive g h,together (fun _ => readable g h D)⟩

end Return.Circles.Ordering

/- Every individual colour occurs with bounded gaps on all
   late cycles. Both bounds are independent of the input data.
   There is no common bound for infinitely many colours. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}

theorem nearby (g : 7 ≤ q) (a : 0 ≤ l) (h : l+reach q n ≤ (b:ℤ))
    (f : access F n) (D : Data) (i : ℕ) :
    ∃ u, l ≤ u ∧ u < l+reach q n ∧ word q b D i u ∈ F := by
  obtain ⟨x,y,c,e,w,k,_⟩ := ready g a n
  have p : clock x = 2*n := (clock_correct _).trans (reads k)
  have r1 : task x = n := by unfold task;omega
  have j := positive (2*n)
  have r := room g n
  have b1 := Int.mul_le_mul_of_nonneg_left (by omega : x+1 ≤ y+1) (by omega : 0 ≤ q)
  have m := seen g (by omega : q ≤ (b:ℤ)) (by omega : q*(x+1) ≤ (b:ℤ))
    (positive_rank k) (by rwa [r1]) D i
  rw [mul_add q x,mul_one] at b1
  have u := position q D i x
  exact ⟨_,by omega,by omega,m⟩

def recurring (A : Data → Script) :=
  ∀ j, ∃ r k : ℕ, ∀ D : Data, ∀ i > k, ∀ t : ℤ,
    ∃ u, around t r u ∧ A D i u = j

theorem regular (g : 7 ≤ q) (h : grows B) : recurring (write q B) := by
  intro j
  let n := Nat.pair (name {j}) 0
  have f : access {j} n := by simp [access,subject,n]
  have w := room g n
  have r := size g n
  obtain ⟨k,y⟩ := h (2*reach q n)
  refine ⟨radius q n,k,fun D i a t => ?_⟩
  have m := y i a
  let s := t%(B i:ℤ)
  have p : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have b : s < (B i:ℤ) := Int.emod_lt_of_pos _ (by omega)
  let c := if s < reach q n then s else s-reach q n
  have d : 0 ≤ c ∧ c+reach q n ≤ (B i:ℤ) ∧ s-reach q n ≤ c ∧ c ≤ s := by
    dsimp only [c];split <;> omega
  obtain ⟨u,l,z,e⟩ := nearby g d.1 d.2.1 f D i
  refine ⟨t+(u-s),by unfold around;omega,?_⟩
  unfold write
  have x : t%(B i:ℤ)=s := rfl
  rw [reduce_offset t (u-s) (by omega) (by omega),x,show s+(u-s) = u by omega]
  exact e

theorem letters_late (g : 7 ≤ q) (h : grows B) (D : Data) :
    frequent (write q B D) := by
  intro j
  obtain ⟨r,k,p⟩ := regular g h j
  exact ⟨r,k,p D⟩

end Return.Circles.Ordering

#print axioms Return.Circles.Ordering.at_member
#print axioms Return.Circles.Ordering.disclosed_here
#print axioms Return.Circles.Ordering.compare
#print axioms Return.Circles.Ordering.near
#print axioms Return.Circles.Ordering.inside
#print axioms Return.Circles.Ordering.shared
#print axioms Return.Circles.Ordering.exclusive
#print axioms Return.Circles.Ordering.nonzero
#print axioms Return.Circles.Ordering.paper_dot
#print axioms Return.Circles.Ordering.indices
#print axioms Return.Circles.Ordering.address
#print axioms Return.Circles.Ordering.unbroken
#print axioms Return.Circles.Ordering.truthful
#print axioms Return.Circles.Ordering.room
#print axioms Return.Circles.Ordering.ready
#print axioms Return.Circles.Ordering.seen
#print axioms Return.Circles.Ordering.marks
#print axioms Return.Circles.Ordering.size
#print axioms Return.Circles.Ordering.two_in_line
#print axioms Return.Circles.Ordering.transfer
#print axioms Return.Circles.Ordering.reads_out
#print axioms Return.Circles.Ordering.readable
#print axioms Return.Circles.Ordering.answers
#print axioms Return.Circles.Ordering.nearby
#print axioms Return.Circles.Ordering.regular
#print axioms Return.Circles.Ordering.letters_late
