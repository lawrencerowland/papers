import Readings

/- A block contains a fixed letter in one of four possible
   positions. The data change only the position of the letter.
   Block zero has a unique letter so even the least periods
   can be fixed beforehand. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}

def task (x : ℤ) := clock x / 2

def driver (i : ℕ) (x : ℤ) :=
  if h : (subject (task x)).Nonempty then
    Controls.chooseLamp ⟨_,h⟩ (ticket x)
  else i

def seal (i b : ℕ) :=
  i + (Finset.range b).sup (fun n => driver i n) + 1

def letter (i b : ℕ) (x : ℤ) := if x=0 then seal i b else driver i x

def slot (q : ℤ) (D : Data) (i : ℕ) (x : ℤ) :=
  if D (task x) i then q - 7 + 3*(clock x % 2 : ℕ) else q - 6 + (clock x % 2 : ℕ)

def word (q : ℤ) (b : ℕ) (D : Data) (i : ℕ) (t : ℤ) :=
  if (b:ℤ) < q then if t=0 then seal i b else i
  else if q*(t/q+1) ≤ (b:ℤ) ∧ t%q=slot q D i (t/q) then letter i b (t/q)
  else i

def write (q : ℤ) (B : Budget) (D : Data) : Script :=
  fun i t => word q (B i) D i (t%(B i:ℤ))

theorem periodic (q : ℤ) (B : Budget) (D : Data) :
    respects B (write q B D) := by
  intro i t
  unfold write
  rw [show (t+(B i:ℤ))%(B i:ℤ) = t%(B i:ℤ) by simp]

theorem one (q : ℤ) (B : Budget) (i : ℕ) (t : ℤ) :
    ∃ n, ∀ D E : Data, D n i = E n i → write q B D i t = write q B E i t := by
  refine ⟨task ((t%(B i:ℤ))/q),fun D E h => ?_⟩
  unfold write word slot
  rw [h]

theorem reserved (i b : ℕ) : i < seal i b := by unfold seal;omega

theorem lower (h : 0 ≤ x) (a : x < (b:ℤ)) : driver i x < seal i b := by
  have h0 := Int.toNat_of_nonneg h
  have e := Finset.le_sup (f:=fun n : ℕ => driver i n)
    (Finset.mem_range.mpr (show x.toNat < b by omega))
  simp only [h0] at e
  unfold seal;omega

theorem position (q : ℤ) (D : Data) (i : ℕ) (x : ℤ) :
    q-7 ≤ slot q D i x ∧ slot q D i x < q := by
  unfold slot;split <;> omega

theorem choice (q : ℤ) (D : Data) (i : ℕ) (x : ℤ) :
    slot q D i x = q-7 ∨ slot q D i x = q-6 ∨ slot q D i x = q-5 ∨ slot q D i x = q-4 := by
  unfold slot;split <;> omega

theorem split_at (h : 0 ≤ u) (y : u < q) (x : ℤ) :
    (q*x+u)/q=x ∧ (q*x+u)%q=u := by
  rw [add_comm,Int.add_mul_ediv_left u x (by omega),Int.ediv_eq_zero_of_lt h y,zero_add]
  have e := Int.ediv_add_emod (u+q*x) q
  rw [Int.add_mul_ediv_left u x (by omega),Int.ediv_eq_zero_of_lt h y,zero_add] at e
  exact ⟨rfl,by omega⟩

theorem land (g : 7 ≤ q) (D : Data) (i : ℕ)
    (a : q ≤ (b:ℤ)) (l : q*(x+1) ≤ (b:ℤ)) :
    word q b D i (q*x+slot q D i x) = letter i b x := by
  have w := position q D i x
  obtain ⟨s,f⟩ := split_at (by omega : 0 ≤ slot q D i x) w.2 x
  simp only [word,if_neg (not_lt.mpr a),s,f,and_true,if_pos l]

end Return.Circles.Ordering

/- Certify the least period directly. The single seal has
   a fresh letter on its cycle and every nonzero rotation
   of a cycle moves its seal. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}

theorem digits (g : 0 < q) (a : 0 ≤ t) :
    0 ≤ t/q ∧ t/q ≤ t ∧ 0 ≤ t%q ∧ t%q < q := by
  exact ⟨by simpa using Int.ediv_le_ediv g a,Int.ediv_le_self q a,
    Int.emod_nonneg t g.ne',Int.emod_lt_of_pos t g⟩

def first (q : ℤ) (D : Data) (i b : ℕ) := if (b:ℤ) < q then 0 else slot q D i 0

theorem first_bounds (g : 7 ≤ q) (h : 0 < b) (D : Data) (i : ℕ) :
    0 ≤ first q D i b ∧ first q D i b < (b:ℤ) := by
  have y := position q D i 0
  unfold first
  split <;> omega

theorem at_zero (g : 7 ≤ q) (b : ℕ) (D : Data) (i : ℕ) :
    word q b D i (first q D i b) = seal i b := by
  by_cases a : (b:ℤ) < q
  · simp [first,word,a]
  have k := land g D i (not_lt.mp a) (x:=0) (by simpa using not_lt.mp a)
  simpa [letter,first,a] using k

theorem only_zero (g : 7 ≤ q) (a : 0 ≤ t) (c : t < (b:ℤ))
    (e : word q b D i t = seal i b) : t = first q D i b := by
  have w := reserved i b
  have f := digits (by omega : 0 < q) a
  have l := lower (i:=i) f.1 (by omega : t/q < (b:ℤ))
  unfold word at e
  unfold first
  split at e
  · rename_i h
    rw [if_pos h]
    split at e <;> omega
  rename_i h
  rw [if_neg h]
  split at e
  · rename_i y
    have d : t/q = 0 := by unfold letter at e;split at e <;> omega
    have v := Int.ediv_add_emod t q
    rw [y.2,d,mul_zero] at v
    omega
  omega

def primitive (B : Budget) (M : Script) :=
  ∀ i d, 0 < d → d < (B i:ℤ) → ∃ t, M i (t+d) ≠ M i t

theorem shortest (g : 7 ≤ q) (B : Budget) (D : Data) : primitive B (write q B D) := by
  intro i d a c
  have h := first_bounds g (by omega : 0 < B i) D i
  let s := first q D i (B i)
  refine ⟨s,fun e => ?_⟩
  unfold write at e
  rw [Int.emod_eq_of_lt h.1 h.2,at_zero g] at e
  have p : 0 < (B i:ℤ) := by omega
  have y := only_zero g (Int.emod_nonneg _ p.ne') (Int.emod_lt_of_pos _ p) e
  have z : (d+s)%(B i:ℤ) = (0+s)%(B i:ℤ) := by
    rw [add_comm d,zero_add,Int.emod_eq_of_lt h.1 h.2];exact y
  have k := Int.emod_add_cancel_right s |>.mp z
  rw [Int.emod_eq_of_lt a.le c,Int.zero_emod] at k
  omega

end Return.Circles.Ordering

/- Forward words of diameter q-7 see at most one distinguished
   position. If one is seen, it belongs to the very same block
   in which the observation began. Check also the incomplete
   last block and the join of the cycle. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}

theorem beyond (h : q ≤ (b:ℤ)) (a : 0 ≤ u) (d : u < q-7)
    (D : Data) (i : ℕ) (x : ℤ) : word q b D i (q*x+u) = i := by
  have y := position q D i x
  obtain ⟨s,f⟩ := split_at a (by omega : u<q) x
  simp only [word,if_neg (not_lt.mpr h),s,f,ne_of_lt (lt_of_lt_of_le d y.1),
    and_false,if_false]

theorem next_block (g : 7 ≤ q) (h : q ≤ (b:ℤ)) (a : 0 ≤ t) (d : t < (b:ℤ))
    (k : 0 ≤ y) (z : y ≤ q-7) (u : q ≤ t%q+y) (D : Data) (i : ℕ) :
    word q b D i ((t+y)%(b:ℤ)) = i := by
  have w := digits (by omega : 0 < q) a
  by_cases c : t+y < (b:ℤ)
  · have e := Int.ediv_add_emod t q
    rw [Int.emod_eq_of_lt (by omega) c]
    conv_lhs => arg 5;rw [show t+y=q*(t/q+1)+(t%q+y-q) by rw [mul_add,mul_one];omega]
    exact beyond h (by omega) (by omega) D i _
  have l : (t+y)%(b:ℤ) = t+y-(b:ℤ) := by
    have z0 := (split_at (by omega : 0 ≤ t+y-(b:ℤ))
      (by omega : t+y-(b:ℤ) < (b:ℤ)) 1).2
    rwa [mul_one,show (b:ℤ)+(t+y-(b:ℤ))=t+y by omega] at z0
  rw [l]
  simpa using beyond h (by omega : 0 ≤ t+y-(b:ℤ)) (by omega) D i 0

theorem same_block (g : 7 ≤ q) (h : q ≤ (b:ℤ)) (a : 0 ≤ t) (d : t < (b:ℤ))
    (k : 0 ≤ y) (z : y ≤ q-7) (u : t%q+y < q) (D : Data) (i : ℕ) :
    word q b D i ((t+y)%(b:ℤ)) =
      if q*(t/q+1) ≤ (b:ℤ) ∧ t%q+y = slot q D i (t/q) then letter i b (t/q)
      else i := by
  have w := digits (by omega : 0 < q) a
  have e := Int.ediv_add_emod t q
  by_cases c : t+y < (b:ℤ)
  · rw [Int.emod_eq_of_lt (by omega) c]
    obtain ⟨s,f⟩ := split_at (by omega) u (t/q)
    rw [show q*(t/q)+(t%q+y) = t+y by omega] at s f
    simp only [word,if_neg (not_lt.mpr h),s,f]
  have l : (t+y)%(b:ℤ) = t+y-(b:ℤ) := by
    have z0 := (split_at (by omega : 0 ≤ t+y-(b:ℤ))
      (by omega : t+y-(b:ℤ) < (b:ℤ)) 1).2
    rwa [mul_one,show (b:ℤ)+(t+y-(b:ℤ))=t+y by omega] at z0
  have o : (b:ℤ) < q*(t/q+1) := by rw [mul_add,mul_one];omega
  rw [l,if_neg (fun a => (not_le.mpr o) a.1)]
  simpa using beyond h (by omega : 0 ≤ t+y-(b:ℤ)) (by omega) D i 0

theorem single_view (g : 7 ≤ q) (h : q ≤ (b:ℤ)) (a : 0 ≤ t) (d : t < (b:ℤ))
    (k : 0 ≤ y) (z : y ≤ q-7) (D : Data) (i : ℕ) :
    word q b D i ((t+y)%(b:ℤ)) =
      if q*(t/q+1) ≤ (b:ℤ) ∧ t%q+y = slot q D i (t/q) then letter i b (t/q)
      else i := by
  rcases lt_or_ge (t%q+y) q with u|u
  · exact same_block g h a d k z u D i
  rw [next_block g h a d k z u D i]
  have y0 := position q D i (t/q)
  rw [if_neg (fun e => (by omega : t%q+y ≠ slot q D i (t/q)) e.2)]

end Return.Circles.Ordering

/- Match the starting points bijectively. Within each full
   block rotate the set of starts by the displacement of its mark.
   Leave the incomplete block alone. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}

def spin (q x d e : ℤ) := (x+(e-d))%q

theorem back (a : 0 ≤ x) (c : x < q) (d e : ℤ) :
    spin q (spin q x d e) e d = x := by
  unfold spin
  rw [Int.emod_add_emod,show x+(e-d)+(d-e)=x by omega,Int.emod_eq_of_lt a c]

theorem carries (a : 0 ≤ y) (h : y ≤ d) (k : y ≤ e) (b : d < q) (c : e < q)
    (u : 0 ≤ x) (v : x < q) :
    x+y=d ↔ spin q x d e+y=e := by
  constructor
  · intro p
    unfold spin
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  intro p
  have f : spin q (spin q x d e) e d + y = d := by
    rw [spin,Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rwa [back u v] at f

def slide (q : ℤ) (b : ℕ) (D E : Data) (i : ℕ) (t : ℤ) :=
  if q*(t/q+1) ≤ (b:ℤ) then
    q*(t/q)+spin q (t%q) (slot q D i (t/q)) (slot q E i (t/q))
  else t

theorem coordinates (g : 7 ≤ q) (a : 0 ≤ t) (c : t < (b:ℤ)) (D E : Data) (i : ℕ) :
    0 ≤ slide q b D E i t ∧ slide q b D E i t < (b:ℤ) ∧
    slide q b D E i t / q = t/q ∧
    (q*(t/q+1) ≤ (b:ℤ) → slide q b D E i t % q =
       spin q (t%q) (slot q D i (t/q)) (slot q E i (t/q))) := by
  have v := digits (by omega : 0 < q) a
  unfold slide
  split
  · rename_i h
    have w : 0 ≤ q*(t/q) := Int.mul_nonneg (by omega) v.1
    rw [mul_add,mul_one] at h
    let u := spin q (t%q) (slot q D i (t/q)) (slot q E i (t/q))
    have d : 0 ≤ u := Int.emod_nonneg _ (by omega)
    have l : u < q := Int.emod_lt_of_pos _ (by omega)
    exact ⟨by omega,by omega,(split_at d l (t/q)).1,fun _ => (split_at d l (t/q)).2⟩
  exact ⟨a,c,rfl,fun y => by contradiction⟩

theorem undone (g : 7 ≤ q) (a : 0 ≤ t) (c : t < (b:ℤ)) (D E : Data) (i : ℕ) :
    slide q b E D i (slide q b D E i t) = t := by
  obtain ⟨_,_,h,y⟩ := coordinates g a c D E i
  have w := digits (by omega : 0 < q) a
  rw [slide,h]
  split
  · rename_i e
    rw [y e,back w.2.2.1 w.2.2.2]
    exact Int.ediv_add_emod t q
  rename_i b
  exact if_neg b

end Return.Circles.Ordering

/- A single permutation per cycle matches all forward words of
   diameter q-7, including starts near the join. No projection of
   letters or deletion of exceptional cycles occurs here. -/
open Set Function
namespace Return.Circles.Ordering
open Track Rates
variable {i j k m n r b : ℕ} {l p t u v : ℤ} {F U : Set ℕ}
variable {M N : Script} {B : Budget}
variable {D E : Data} {Q R : Fact} {H : Set ℕ}
variable {L : Menu} {T : Stock ℕ}

variable {x y z a c q d e w : ℤ}

theorem very_same (g : 7 ≤ q) (a : 0 ≤ t) (c : t < (b:ℤ)) (D E : Data) (i : ℕ)
    (k : 0 ≤ y) (z : y ≤ q-7) :
    word q b D i ((t+y)%(b:ℤ)) =
    word q b E i ((slide q b D E i t+y)%(b:ℤ)) := by
  obtain ⟨u,v,h,l⟩ := coordinates g a c D E i
  have d := digits (by omega : 0 < q) a
  have m := position q D i (t/q)
  have n := position q E i (t/q)
  by_cases s : q*(t/q+1) ≤ (b:ℤ)
  · have w := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ t/q+1) (by omega : 0 ≤ q)
    rw [mul_one] at w
    rw [single_view g (by omega) a c k z,single_view g (by omega) u v k z,h,l s]
    simp only [← carries k (z.trans m.1) (z.trans n.1) m.2 n.2 d.2.2.1 d.2.2.2]
  rw [show slide q b D E i t = t from if_neg s]
  by_cases o : (b:ℤ) < q
  · simp only [word,if_pos o]
  rw [single_view g (by omega) a c k z,single_view g (by omega) a c k z]
  simp only [s,false_and,if_false]

abbrev Starts (b : ℕ) := {t : ℤ // 0 ≤ t ∧ t < (b:ℤ)}

def moved (g : 7 ≤ q) (b : ℕ) (D E : Data) (i : ℕ) (x : Starts b) : Starts b :=
  let h := coordinates g x.property.1 x.property.2 D E i
  ⟨_,h.1,h.2.1⟩

def matchUp (g : 7 ≤ q) (b : ℕ) (D E : Data) (i : ℕ) : Equiv.Perm (Starts b) where
  toFun := moved g b D E i
  invFun := moved g b E D i
  left_inv x := Subtype.ext (undone g x.property.1 x.property.2 D E i)
  right_inv x := Subtype.ext (undone g x.property.1 x.property.2 E D i)

def indistinguishable (B : Budget) (q : ℤ) (M N : Script) :=
  ∀ i, ∃ w : Equiv.Perm (Starts (B i)), ∀ t, ∀ y : ℤ, 0 ≤ y → y ≤ q-7 →
    M i (t.val+y) = N i ((w t).val+y)

theorem equal_counts (g : 7 ≤ q) (B : Budget) (D E : Data) :
    indistinguishable B q (write q B D) (write q B E) :=
  fun i => ⟨matchUp g _ D E i,fun t _ k z =>
    very_same g t.property.1 t.property.2 D E i k z⟩

end Return.Circles.Ordering

#print axioms Return.Circles.Ordering.periodic
#print axioms Return.Circles.Ordering.one
#print axioms Return.Circles.Ordering.reserved
#print axioms Return.Circles.Ordering.lower
#print axioms Return.Circles.Ordering.position
#print axioms Return.Circles.Ordering.choice
#print axioms Return.Circles.Ordering.split_at
#print axioms Return.Circles.Ordering.land
#print axioms Return.Circles.Ordering.digits
#print axioms Return.Circles.Ordering.first_bounds
#print axioms Return.Circles.Ordering.at_zero
#print axioms Return.Circles.Ordering.only_zero
#print axioms Return.Circles.Ordering.shortest
#print axioms Return.Circles.Ordering.beyond
#print axioms Return.Circles.Ordering.next_block
#print axioms Return.Circles.Ordering.same_block
#print axioms Return.Circles.Ordering.single_view
#print axioms Return.Circles.Ordering.back
#print axioms Return.Circles.Ordering.carries
#print axioms Return.Circles.Ordering.coordinates
#print axioms Return.Circles.Ordering.undone
#print axioms Return.Circles.Ordering.very_same
#print axioms Return.Circles.Ordering.equal_counts
