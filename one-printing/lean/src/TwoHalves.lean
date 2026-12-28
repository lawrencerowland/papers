import Stability

/- Swapping a single pair in an alternating stretch leaves a
   visible double mark, whatever the parity of the chosen edge.
   The stretch still has no three consecutive marks. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {s e h l : Bool}

def in_pair (d z : ℤ) := z = d ∨ z = d+1

def alternating (p z : ℤ) := (z-p)%2 = 0

def stripe (d p : ℤ) (s e : Bool) (z : ℤ) :=
  if s = e then alternating p z else (alternating p z ↔ ¬in_pair d z)

theorem no_three : ¬(stripe d p s e z ∧ stripe d p s e (z+1) ∧ stripe d p s e (z+2)) := by
  by_cases a : s = e <;> simp only [stripe,a,ite_true,ite_false,alternating,in_pair] <;> omega

theorem double (a : s ≠ e) :
    ∃ u, d-1 ≤ u ∧ u ≤ d+1 ∧ stripe d p s e u ∧ stripe d p s e (u+1) := by
  simp only [stripe,if_neg a,alternating,in_pair]
  by_cases h : (d-p)%2 = 0
  · exact ⟨d+1,by omega⟩
  exact ⟨d-1,by omega⟩

theorem no_double (v : stripe d p s e z) (b : stripe d p s e (z+1)) : s ≠ e := by
  rintro rfl
  simp only [stripe,ite_true,alternating] at *
  omega

def height (n : ℕ) (s : Bool) : ℤ := 4+2*(n%2:ℕ)+(if s then 1 else 0)

theorem height_range (n : ℕ) (s : Bool) : 4 ≤ height n s ∧ height n s ≤ 7 := by
  unfold height;split <;> omega

theorem recover_height (b : height n s = height m h) : n%2 = m%2 ∧ s = h := by
  cases s <;> cases h <;> simp [height] at * <;> omega

def mark (q d p : ℤ) (n : ℕ) (s e : Bool) (z : ℤ) :=
  (1 ≤ z ∧ z ≤ height n s) ∨ (12 ≤ z ∧ z ≤ q-6 ∧ stripe d p s e z)

theorem header (v : z < 12) : mark q d p n s e z ↔ 1 ≤ z ∧ z ≤ height n s := by
  simp [mark,not_le.mpr v]

theorem tail_mark (a : 12 ≤ z) (v : z ≤ q-6) :
    mark q d p n s e z ↔ stripe d p s e z := by
  have := height_range n s
  simp [mark,a,v,show ¬ z ≤ height n s by omega]

theorem last_mark (v : 24 ≤ q) (a : mark q d p n s e z) : 1 ≤ z ∧ z ≤ q-6 := by
  have := height_range n s
  unfold mark at a
  omega

theorem align (f : ¬mark q d p n s e z)
    (a : mark q d p n s e (z+1)) (b : mark q d p n s e (z+2))
    (c : mark q d p n s e (z+3)) : z=0 := by
  have := height_range n s
  rcases a with a|a
  · by_contra v
    exact f (Or.inl ⟨by omega,by omega⟩)
  have l : stripe d p s e (z+2) := (b.resolve_left (by omega)).2.2
  have u : stripe d p s e (z+3) := (c.resolve_left (by omega)).2.2
  exact (no_three (d:=d) (p:=p) (s:=s) (e:=e) (z:=z+1)
    ⟨a.2.2,by rwa [show z+1+1=z+2 by omega],by rwa [show z+1+2=z+3 by omega]⟩).elim

end Return.Circles.Placement

/- Four possible headers record the parity of the rank and
   the proposed answer. In the tail, the existence of
   neighbouring marks tells whether to change that answer. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {s e h l : Bool}

def safe (q d : ℤ) := 20 ≤ d ∧ d+10 ≤ q

def doubled (q : ℤ) (W : ℤ → Prop) :=
  ∃ u, 12 ≤ u ∧ u+1 ≤ q-6 ∧ W u ∧ W (u+1)

theorem doubled_iff (v : safe q d) :
    doubled q (mark q d p n s e) ↔ s ≠ e := by
  constructor
  · rintro ⟨j,a,b,c,w⟩
    exact no_double ((tail_mark a (by omega)).mp c) ((tail_mark (by omega) b).mp w)
  intro m
  obtain ⟨j,a,b,c,w⟩ := double (d:=d) (p:=p) m
  unfold safe at v
  exact ⟨j,by omega,by omega,(tail_mark (by omega) (by omega)).mpr c,
    (tail_mark (by omega) (by omega)).mpr w⟩

def sameMarks (q : ℤ) (V W : ℤ → Prop) :=
  ∀ u, 0 ≤ u → u < q → (V u ↔ W u)

theorem same_doubles {V W : ℤ → Prop} (a : sameMarks q V W) :
    doubled q V ↔ doubled q W := by
  constructor <;> rintro ⟨j,b,c,v,w⟩
  · exact ⟨j,b,c,(a j (by omega) (by omega)).mp v,(a (j+1) (by omega) (by omega)).mp w⟩
  exact ⟨j,b,c,(a j (by omega) (by omega)).mpr v,(a (j+1) (by omega) (by omega)).mpr w⟩

theorem same_height (a : 24 ≤ q)
    (w : sameMarks q (mark q d p n s e) (mark q x y m h l)) : height n s = height m h := by
  have c := height_range n s
  have b := height_range m h
  have f := w (height n s) (by omega) (by omega)
  have t := w (height m h) (by omega) (by omega)
  rw [header (by omega),header (by omega)] at f t
  omega

theorem read_tile (a : safe q d) (b : safe q x)
    (w : sameMarks q (mark q d p n s e) (mark q x y m h l)) :
    n%2=m%2 ∧ e=l := by
  obtain ⟨o,rfl⟩ := recover_height (same_height (by unfold safe at a;omega) w)
  have c := same_doubles w
  rw [doubled_iff a,doubled_iff b] at c
  exact ⟨o,by cases s <;> cases e <;> cases l <;> simp_all⟩

theorem away (v : ¬in_pair d z) :
    mark q d p n s e z ↔ mark q d p n s l z := by
  simp only [mark,stripe,v,not_false_eq_true,iff_true,ite_self]

theorem across (w : safe q d) (v : e ≠ l) :
    (mark q d p n s e d ↔ mark q d p n s l (d+1)) ∧
    (mark q d p n s e (d+1) ↔ mark q d p n s l d) := by
  unfold safe at w
  simp only [tail_mark (by omega : 12 ≤ d) (by omega : d ≤ q-6),
    tail_mark (by omega : 12 ≤ d+1) (by omega : d+1 ≤ q-6)]
  cases s <;> cases e <;> cases l <;> simp [stripe,alternating,in_pair] at * <;> omega

end Return.Circles.Placement

/- A block of q places has its mutable pair far enough from
   either end that any short inspection meeting it stays inside
   the alternating part. The second copy has the opposite
   header convention and the same phase at the mutable pair. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {s e h l : Bool}

structure Plan where
  q : ℤ
  a : ℕ
  wide : 40 ≤ q
  edge : ℕ → ℤ → ℤ
  room : ∀ i t, (a:ℤ)+20 ≤ edge i t ∧ edge i t + a + 10 ≤ q

variable (P : Plan)

def side (t : ℤ) (c : Bool) := if c then t else 0

def base (q H : ℤ) (c : Bool) (x : ℤ) := side H c + q*(x-1)

def slotAt (i : ℕ) (H : ℤ) (c : Bool) (x : ℤ) :=
  P.edge i (base P.q H c x)

def phase (i : ℕ) (H : ℤ) (c : Bool) (x : ℤ) :=
  slotAt P i H c x - slotAt P i H false x

def bias (s c : Bool) : Bool := if c then !s else s

def payload (i : ℕ) (H : ℤ) (c : Bool) (x : ℤ) (s e : Bool) (z : ℤ) :=
  mark P.q (slotAt P i H c x) (phase P i H c x) (clock x) (bias s c) e z

variable {c : Bool} {H : ℤ}

theorem room_at (i : ℕ) (H : ℤ) (c : Bool) (x : ℤ) :
    (P.a:ℤ)+20 ≤ slotAt P i H c x ∧ slotAt P i H c x + P.a + 10 ≤ P.q :=
  P.room _ _

theorem safe_at (i : ℕ) (H : ℤ) (c : Bool) (x : ℤ) :
    safe P.q (slotAt P i H c x) := by
  have := room_at P i H c x
  unfold safe;omega

theorem on_stripe (i : ℕ) (H : ℤ) (c : Bool) (x : ℤ)
    (s e : Bool) (a : -(P.a:ℤ) ≤ z) (b : z ≤ P.a+1) :
    payload P i H c x s e (slotAt P i H c x + z) ↔
      (if bias s c = e then (slotAt P i H false x + z)%2 = 0
        else ((slotAt P i H false x + z)%2 = 0 ↔ ¬in_pair 0 z)) := by
  have u := room_at P i H c x
  unfold payload
  rw [tail_mark (by omega) (by omega)]
  unfold stripe alternating phase in_pair
  split <;> omega

theorem partner (v : e ≠ l) (i : ℕ) (H : ℤ) (c : Bool) (x : ℤ) (s : Bool)
    (a : -(P.a:ℤ) ≤ z) (b : z ≤ P.a+1) :
    payload P i H c x s e (slotAt P i H c x+z) ↔
    payload P i H (!c) x s l (slotAt P i H (!c) x+z) := by
  rw [on_stripe _ _ _ _ _ _ _ a b,on_stripe _ _ _ _ _ _ _ a b]
  have p : bias s c = e ↔ bias s (!c) = l := by
    cases s <;> cases c <;> cases e <;> cases l <;> simp [bias] at *
  simp only [p]

theorem no_trace (i j : ℕ) (H G : ℤ) (x z : ℤ) (s : Bool) :
    payload P i H false x s s z ↔ payload P j G false x s s z := by
  simp [payload,mark,phase,bias,stripe]

theorem first_four (v : 1 ≤ z) (b : z ≤ 4) : payload P i H c x s e z := by
  have := height_range (clock x) (bias s c)
  exact Or.inl ⟨v,by omega⟩

theorem blank_at_zero : ¬payload P i H c x s e 0 := by
  simp [payload,mark]

end Return.Circles.Placement

/- In addition to the set of observers to avoid, schedule a
   finite set of proposed yes answers. For a suitable long run
   all answers which this group can see agree with the guesses.
   Then the first copy shows no trace of the allowed edges. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
abbrev Paint := ℕ → ℤ → Bool
def fixed (A : Data) : Paint := fun i x => A (task x) i
variable {D E : Paint} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}

def tag (x : ℤ) := name.symm (Nat.unpair (name (ticket x))).1

def guesses (x : ℤ) := name.symm (Nat.unpair (name (ticket x))).2

def defaultBit (x : ℤ) := decide (task x ∈ guesses x)

def owner (i : ℕ) (x : ℤ) :=
  if h : (subject (task x)).Nonempty then
    Controls.chooseLamp ⟨_,h⟩ (tag x)
  else i

theorem promise (s h : Finset ℕ) (k r : ℕ) :
    ∃ x : ℤ, ∀ y : ℤ, around x r y →
      k ≤ y ∧ tag y = s ∧ guesses y = h ∧ task y < 2*r+1 := by
  obtain ⟨x,a⟩ := corridor (name.symm (Nat.pair (name s) (name h))) k r
  refine ⟨x,fun y p => ?_⟩
  obtain ⟨l,v,g⟩ := a y p
  have e : ticket y = _ := (ticket_correct _).trans v
  simp only [tag,guesses,e,Equiv.apply_symm_apply,Nat.unpair_pair,Equiv.symm_apply_apply,
    task,clock_correct,and_self,true_and,l]
  omega

theorem member (f : access F (task x)) : owner i x ∈ F := by
  rw [owner,dif_pos f.1]
  exact f.2 (Controls.on_label _ _)

theorem revealed (h : i ∉ F) (y : owner i x ∈ F)
    (v : F.Finite) (w : tag x = v.toFinset) (l : F ⊆ U) :
    access U (task x) ∧ ∀ j, owner i x = owner j x := by
  unfold owner at y ⊢
  split at y
  · rename_i a
    refine ⟨⟨a,fun j b => l ?_⟩,fun j => by rw [dif_pos a,dif_pos a]⟩
    have e := v.mem_toFinset.mpr y
    rw [←w] at e
    apply v.mem_toFinset.mp
    rw [←w]
    by_contra d
    exact Controls.picks_outside ⟨_,a⟩ _ j b d e
  exact (h y).elim

instance decidePayload (P : Plan) (i : ℕ) (H : ℤ) (c : Bool) (x : ℤ) (s e : Bool) (z : ℤ) :
    Decidable (payload P i H c x s e z) := by
  unfold payload mark stripe alternating in_pair
  cases bias s c <;> cases e <;> simp only [Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true] <;> infer_instance

def tile (P : Plan) (D : Paint) (i : ℕ) (H : ℤ) (c : Bool) (x z : ℤ) :=
  if payload P i H c x (defaultBit x) (D i x) z then owner i x else i

theorem read_colour (h : i ∉ F) :
    tile P D i H c x z ∈ F ↔
      owner i x ∈ F ∧ payload P i H c x (defaultBit x) (D i x) z := by
  unfold tile
  split <;> simp_all

theorem invisible_edge (h : i ∉ F) (b : j ∉ F)
    (v : F.Finite) (l : F ⊆ U) (w : tag x = v.toFinset)
    (a : access U (task x) → defaultBit x = D i x ∧ defaultBit x = D j x) (y : k ∈ F) :
    k = tile P D i H false x z ↔ k = tile P D j G false x z := by
  have p : access U (task x) → owner i x = owner j x →
      (k = tile P D i H false x z ↔ k = tile P D j G false x z) := by
    intro u r
    obtain ⟨e,t⟩ := a u
    have c := no_trace P i j H G x z (defaultBit x)
    unfold tile
    rw [←t,←e,r]
    have l1 : k ≠ i := fun e => h (e ▸ y)
    have l2 : k ≠ j := fun e => b (e ▸ y)
    by_cases y0 : payload P i H false x (defaultBit x) (defaultBit x) z
    · rw [if_pos y0,if_pos (c.mp y0)]
    rw [if_neg y0,if_neg (mt c.mpr y0)]
    exact iff_of_false l1 l2
  constructor
  · intro d
    have o := (read_colour h).mp (d ▸ y : tile P D i H false x z ∈ F)
    obtain ⟨u,t⟩ := revealed h o.1 v w l
    exact (p u (t j)).mp d
  intro d
  have o := (read_colour b).mp (d ▸ y : tile P D j G false x z ∈ F)
  obtain ⟨u,t⟩ := revealed b o.1 v w l
  exact (p u (t i).symm).mpr d

end Return.Circles.Placement

/- Each wheel contains two strings of the same number of
   complete tiles and a short final stretch. A seal in the
   latter forces the exact period. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Paint} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}

def count (P : Plan) (b : ℕ) := ((b:ℤ)-1)/(2*P.q)
def half (P : Plan) (b : ℕ) := P.q * count P b

def valid (P : Plan) (b : ℕ) (x : ℤ) := 1 ≤ x ∧ x ≤ count P b

def origin (P : Plan) (b : ℕ) (c : Bool) (x : ℤ) := base P.q (half P b) c x
def firstSide (P : Plan) (b : ℕ) (t : ℤ) := decide (half P b ≤ t)

theorem sizes (P : Plan) (h : 0 < b) :
    0 ≤ count P b ∧ 0 ≤ half P b ∧ 2*half P b < (b:ℤ) ∧ (b:ℤ) ≤ 2*half P b+2*P.q := by
  have g := P.wide
  have l : 0 ≤ count P b := Int.ediv_nonneg (by omega) (by omega)
  have y := Int.mul_nonneg (by omega : 0 ≤ P.q) l
  have v := Int.ediv_add_emod ((b:ℤ)-1) (2*P.q)
  have a := Int.emod_nonneg ((b:ℤ)-1) (by omega : 2*P.q ≠ 0)
  have d := Int.emod_lt_of_pos ((b:ℤ)-1) (by omega : 0 < 2*P.q)
  rw [mul_assoc] at v
  change 2*half P b + _ = _ at v
  change 0 ≤ half P b at y
  exact ⟨l,y,by omega,by omega⟩

theorem half_large (g : grows B) (P : Plan) (a : ℤ) :
    ∃ k, ∀ i > k, 0 < B i ∧ a < half P (B i) := by
  obtain ⟨k,v⟩ := g (max 0 (2*a+2*P.q))
  refine ⟨k,fun i h => ?_⟩
  have t := v i h
  have z : 0 < B i := by omega
  have := sizes P z
  exact ⟨z,by omega⟩

theorem half_bounds (p : valid P b x) :
    0 ≤ P.q*(x-1) ∧ P.q*(x-1)+P.q ≤ half P b := by
  have := P.wide
  have a := Int.mul_le_mul_of_nonneg_left p.2 (by omega : 0 ≤ P.q)
  refine ⟨Int.mul_nonneg (by omega) (by have := p.1;omega),?_⟩
  rwa [mul_sub,mul_one,sub_add_cancel]

theorem block_bounds (p : valid P b x) (c : Bool) :
    0 ≤ origin P b c x ∧ origin P b c x + P.q ≤ 2*half P b := by
  have g := P.wide
  have h := half_bounds p
  cases c <;> simp [origin,base,side] <;> omega

theorem in_side (p : valid P b x) (l : 0 ≤ z) (e : z < P.q) :
    firstSide P b (origin P b c x+z) = c := by
  have h := half_bounds p
  cases c <;> simp [firstSide,origin,base,side] <;> omega

theorem point_coords (_p : valid P b x) (l : 0 ≤ z) (e : z < P.q) :
    let u := origin P b c x+z - side (half P b) c
    u/P.q+1 = x ∧ u%P.q = z := by
  dsimp only [origin,base]
  rw [show side (half P b) c + P.q*(x-1)+z-side (half P b) c = P.q*(x-1)+z by omega]
  obtain ⟨a,y⟩ := split_at l e (x-1)
  exact ⟨by omega,y⟩

theorem from_coords (l : 0 ≤ t) (e : t < half P b) :
    valid P b (t/P.q+1) ∧ 0 ≤ t%P.q ∧ t%P.q < P.q ∧
      P.q*((t/P.q+1)-1)+t%P.q=t := by
  have q := P.wide
  have a := digits (by omega : 0 < P.q) l
  have p : t/P.q < count P b := by
    rw [Int.ediv_lt_iff_lt_mul (by omega : 0 < P.q),mul_comm];exact e
  refine ⟨⟨by omega,by omega⟩,a.2.2.1,a.2.2.2,?_⟩
  rw [add_sub_cancel_right,Int.ediv_add_emod]

theorem locate (a : 0 ≤ t) (e : t < 2*half P b) :
    ∃ (c : Bool) (x z : ℤ), valid P b x ∧ 0 ≤ z ∧ z < P.q ∧ t = origin P b c x+z := by
  by_cases d : t < half P b
  · obtain ⟨y,p,l,h⟩ := from_coords a d
    exact ⟨false,_,_,y,p,l,by simpa [origin,base,side] using h.symm⟩
  obtain ⟨y,p,l,h⟩ := from_coords (by omega : 0 ≤ t-half P b) (by omega : t-half P b < half P b)
  rw [add_sub_cancel_right] at h
  exact ⟨true,_,_,y,p,l,by simp [origin,base,side];omega⟩

end Return.Circles.Placement

/- Only the final stretch contains the seal. The other places
   are filled from the selected tile or the background letter i.
   In either copy each place consults at most one input bit. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Paint} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}

def stamp (i b : ℕ) :=
  i + (Finset.range (b+1)).sup (fun n => owner i n) + 1

def flat (P : Plan) (D : Paint) (i b : ℕ) (t : ℤ) : ℕ :=
  if t < 2*half P b then
    let c := firstSide P b t
    let u := t - side (half P b) c
    tile P D i (half P b) c (u/P.q+1) (u%P.q)
  else if t = 2*half P b then stamp i b else i

def printed (P : Plan) (B : Budget) (D : Paint) : Script :=
  fun i t => flat P D i (B i) (t%(B i:ℤ))

theorem wraps (P : Plan) (B : Budget) (D : Paint) :
    respects B (printed P B D) := by
  intro i t
  simp [printed]

theorem local_input (P : Plan) (B : Budget) (i : ℕ) (t : ℤ) :
    ∃ n, ∀ D E : Paint, D i n = E i n → printed P B D i t = printed P B E i t := by
  let v := t%(B i:ℤ)
  let x := (v-side (half P (B i)) (firstSide P (B i) v))/P.q+1
  refine ⟨x,fun D E h => ?_⟩
  dsimp only [v,x] at h
  simp only [printed,flat,tile,h]

theorem at_tile (v : valid P b x) (a : 0 ≤ z) (d : z < P.q) :
    flat P D i b (origin P b c x+z) = tile P D i (half P b) c x z := by
  have h := block_bounds v c
  obtain ⟨l,u⟩ := point_coords (c:=c) v a d
  simp only [flat,if_pos (by omega : origin P b c x+z < 2*half P b),in_side v a d,l,u]

theorem stamp_high (i b : ℕ) : i < stamp i b := by unfold stamp;omega

theorem owner_low (a : 0 < b) (v : valid P b x) (i : ℕ) : owner i x < stamp i b := by
  have w := sizes P a
  have p := v.1
  have h := half_bounds v
  have e := Int.mul_le_mul_of_nonneg_right (show 1 ≤ P.q by have := P.wide;omega)
    (show 0 ≤ x-1 by omega)
  rw [one_mul] at e
  have t := Int.toNat_of_nonneg (show 0 ≤ x by omega)
  have y := Finset.le_sup (f:=fun n : ℕ => owner i n)
    (Finset.mem_range.mpr (show x.toNat < b+1 by omega))
  simp only [t] at y
  unfold stamp;omega

theorem stamp_only (a : 0 < b) (l : 0 ≤ t) (v : flat P D i b t = stamp i b) :
    t = 2*half P b := by
  have g := stamp_high i b
  by_cases e : t < 2*half P b
  · obtain ⟨c,x,z,h,y,p,rfl⟩ := locate l e
    rw [at_tile h y p] at v
    have := owner_low a h i
    unfold tile at v
    split at v <;> omega
  unfold flat at v
  rw [if_neg e] at v
  split at v <;> omega

theorem least (P : Plan) (B : Budget) (D : Paint) : primitive B (printed P B D) := by
  intro i d a c
  have h := sizes P (by omega : 0 < B i)
  let t := 2*half P (B i)
  have o : 0 ≤ t := by dsimp [t];omega
  have l : t < (B i:ℤ) := by dsimp [t];omega
  have y : flat P D i (B i) t = stamp i (B i) := by simp [flat,t]
  refine ⟨t,fun e => ?_⟩
  unfold printed at e
  rw [Int.emod_eq_of_lt o l,y] at e
  have p : 0 < (B i:ℤ) := by omega
  have u : (t+d)%(B i:ℤ)=t := stamp_only (by omega) (Int.emod_nonneg _ p.ne') e
  have z : (d+t)%(B i:ℤ) = (0+t)%(B i:ℤ) := by
    rw [add_comm d,zero_add,Int.emod_eq_of_lt o l,u]
  have w := (Int.emod_add_cancel_right t).mp z
  rw [Int.emod_eq_of_lt a.le c,Int.zero_emod] at w
  omega

end Return.Circles.Placement

/- The slow schedule gives one location per possible short
   list of input answers. There are finitely many such lists.
   The same cutoff therefore works for all inputs and pairs
   of late wheels. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Paint} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}

theorem in_copy (a : 0 ≤ t) (b0 : t < half P b) :
    flat P D i b (side (half P b) c+t) =
      tile P D i (half P b) c (t/P.q+1) (t%P.q) := by
  obtain ⟨v,h,p,y⟩ := from_coords a b0
  have e := at_tile (D:=D) (i:=i) (c:=c) v h p
  rwa [origin,base,add_assoc,y] at e

theorem offset_near (P : Plan) (a : -(r:ℤ) ≤ z) (l : z ≤ r) (x : ℤ) :
    around x r ((P.q*(x-1)+z)/P.q+1) := by
  have v := Ordering.near (by have := P.wide;omega : 7 ≤ P.q) a l (x-1)
  unfold around at *
  omega

def agreeing (h : Finset ℕ) (r : ℕ) (D : Data) (i : ℕ) :=
  ∀ n < 2*r+1, n ∈ h ↔ D n i = true

def clean (D : Paint) (F : Finset ℕ) (U : Set ℕ) (r : ℕ) (h : Finset ℕ) (x : ℤ) (i : ℕ) :=
  ∀ y, around x r y → tag y = F → guesses y = h → task y < 2*r+1 →
    access U (task y) → defaultBit y = D i y

theorem common_quiet (a : grows B) (P : Plan) (s : F.Finite) (l : F ⊆ U)
    (r : ℕ) (h : Finset ℕ) :
    ∃ k x t, ∀ D : Paint, ∀ i > k, ∀ j > k, clean D s.toFinset U r h x i →
      clean D s.toFinset U r h x j →
      reading (printed P B D) F r i t = reading (printed P B D) F r j t := by
  obtain ⟨x,w⟩ := promise s.toFinset h (r+1) r
  have x0 := (w x (by unfold around;omega)).1
  have g := P.wide
  have p := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ P.q)
    (show 0 ≤ x-1 by omega)
  rw [one_mul] at p
  let t := P.q*(x-1)
  obtain ⟨b,c⟩ := half_large a P (t+r)
  obtain ⟨k,v⟩ := no_late s
  refine ⟨max b k,x,t,fun D i e j f h0 d => ?_⟩
  funext z
  have m : -(r:ℤ) ≤ z.val.1 := z.property.1.1
  have n : z.val.1 ≤ r := z.property.1.2
  obtain ⟨_,p1,p2,u⟩ := w _ (offset_near P m n x)
  obtain ⟨g1,g2⟩ := c i (by omega)
  obtain ⟨j1,j2⟩ := c j (by omega)
  have b1 := sizes P g1
  have b2 := sizes P j1
  have p0 : 0 ≤ t+z.val.1 := by dsimp only [t];omega
  have o : ∀ i, t+z.val.1 < half P (B i) → t+z.val.1 < (B i:ℤ) →
      printed P B D i (t+z.val.1) =
        tile P D i (half P (B i)) false ((t+z.val.1)/P.q+1) ((t+z.val.1)%P.q) := by
    intro i d0 e0
    unfold printed
    rw [Int.emod_eq_of_lt p0 e0]
    simpa only [side,Bool.false_eq_true,if_false,zero_add] using
      in_copy (D:=D) (i:=i) (c:=false) p0 d0
  unfold reading
  rw [o i (by omega) (by omega),o j (by omega) (by omega)]
  apply propext
  exact invisible_edge (v _ (by omega)) (v _ (by omega)) s l p1
    (fun a0 => ⟨h0 _ (offset_near P m n x) p1 p2 u a0,
      d _ (offset_near P m n x) p1 p2 u a0⟩) z.property.2

theorem common_fixed (a : grows B) (P : Plan) (s : F.Finite) (l : F ⊆ U)
    (r : ℕ) (h : Finset ℕ) :
    ∃ k t, ∀ D : Data, ∀ i > k, ∀ j > k, agreeing h r D i → agree D U (2*r+1) i j →
      reading (printed P B (fixed D)) F r i t = reading (printed P B (fixed D)) F r j t := by
  obtain ⟨k,x,t,w⟩ := common_quiet a P s l r h
  refine ⟨k,t,fun D i p j q u v => w (fixed D) i p j q ?_ ?_⟩
  · intro y _ _ z e _
    exact Bool.eq_iff_iff.mpr (by simp only [defaultBit,fixed,z,decide_eq_true_eq,u _ e])
  intro y _ _ z e b
  exact Bool.eq_iff_iff.mpr (by simp only [defaultBit,fixed,z,decide_eq_true_eq,u _ e,v _ e b])

theorem only_requested {D : Data} (a : grows B) (p : visible (printed P B (fixed D)) U Q) :
    licensed D U Q := by
  classical
  obtain ⟨F,r,k,f,l,y⟩ := p
  let V := (Finset.range (2*r+1)).powerset
  choose b t w using fun h : V => common_fixed a P f l r h.val
  obtain ⟨m,c⟩ := (finite_range b).bddAbove
  refine ⟨2*r+1,max k m,fun i e j o u => ?_⟩
  let W := (Finset.range (2*r+1)).filter fun n => D n i = true
  let h : V := ⟨W,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have s : agreeing h.val r D i := by
    intro n a
    simp [h,W,a]
  have g := c (mem_range_self (f:=b) h)
  exact y _ (by omega) _ (by omega) _ _ (w h D i (by omega) j (by omega) s u)

end Return.Circles.Placement

#print axioms Return.Circles.Placement.no_three
#print axioms Return.Circles.Placement.double
#print axioms Return.Circles.Placement.no_double
#print axioms Return.Circles.Placement.height_range
#print axioms Return.Circles.Placement.recover_height
#print axioms Return.Circles.Placement.header
#print axioms Return.Circles.Placement.tail_mark
#print axioms Return.Circles.Placement.last_mark
#print axioms Return.Circles.Placement.align
#print axioms Return.Circles.Placement.doubled_iff
#print axioms Return.Circles.Placement.same_doubles
#print axioms Return.Circles.Placement.same_height
#print axioms Return.Circles.Placement.read_tile
#print axioms Return.Circles.Placement.away
#print axioms Return.Circles.Placement.across
#print axioms Return.Circles.Placement.room_at
#print axioms Return.Circles.Placement.safe_at
#print axioms Return.Circles.Placement.on_stripe
#print axioms Return.Circles.Placement.partner
#print axioms Return.Circles.Placement.no_trace
#print axioms Return.Circles.Placement.first_four
#print axioms Return.Circles.Placement.blank_at_zero
#print axioms Return.Circles.Placement.promise
#print axioms Return.Circles.Placement.member
#print axioms Return.Circles.Placement.revealed
#print axioms Return.Circles.Placement.read_colour
#print axioms Return.Circles.Placement.invisible_edge
#print axioms Return.Circles.Placement.sizes
#print axioms Return.Circles.Placement.half_large
#print axioms Return.Circles.Placement.half_bounds
#print axioms Return.Circles.Placement.block_bounds
#print axioms Return.Circles.Placement.in_side
#print axioms Return.Circles.Placement.point_coords
#print axioms Return.Circles.Placement.from_coords
#print axioms Return.Circles.Placement.locate
#print axioms Return.Circles.Placement.wraps
#print axioms Return.Circles.Placement.local_input
#print axioms Return.Circles.Placement.at_tile
#print axioms Return.Circles.Placement.stamp_high
#print axioms Return.Circles.Placement.owner_low
#print axioms Return.Circles.Placement.stamp_only
#print axioms Return.Circles.Placement.least
#print axioms Return.Circles.Placement.in_copy
#print axioms Return.Circles.Placement.offset_near
#print axioms Return.Circles.Placement.common_quiet
#print axioms Return.Circles.Placement.common_fixed
#print axioms Return.Circles.Placement.only_requested
