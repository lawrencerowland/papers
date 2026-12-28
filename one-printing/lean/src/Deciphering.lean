import TwoHalves

/- From any starting point, walk past a join if necessary.
   A bounded forward displacement reaches any desired length
   inside one copy, provided the halves are long enough.
   Do this for both readings inside one common window. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Paint} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}

def straight (P : Plan) (b : ℕ) (t l : ℤ) (c : Bool) (u : ℤ) :=
  0 ≤ u ∧ u+l < half P b ∧
    ∀ z : ℤ, 0 ≤ z → z ≤ l → (t+z)%(b:ℤ) = side (half P b) c + (u+z)

theorem straight_of (h : 0 < b) (e : t%(b:ℤ) = side (half P b) c + u)
    (a : 0 ≤ u) (d : u+x < half P b) : straight P b t x c u := by
  have g := sizes P h
  refine ⟨a,d,fun z p l => ?_⟩
  rw [reduce_offset t z (by rw [e];cases c <;> simp [side] <;> omega)
    (by rw [e];cases c <;> simp [side] <;> omega),e,add_assoc]

theorem skip (h : 0 < b) (a : 0 ≤ x) (w : x < half P b) (t : ℤ) :
    ∃ z, 0 ≤ z ∧ z ≤ x+2*P.q ∧ ∃ c u, straight P b (t+z) x c u := by
  have b0 : 0 < (b:ℤ) := by omega
  let s := t%(b:ℤ)
  have p : 0 ≤ s := Int.emod_nonneg _ b0.ne'
  have d : s < (b:ℤ) := Int.emod_lt_of_pos _ b0
  have g := sizes P h
  have l := P.wide
  by_cases v : s+x < half P b
  · exact ⟨0,le_rfl,by omega,false,s,straight_of h (by simp [side,s]) p v⟩
  by_cases m : s < half P b
  · have e : (t+(half P b-s))%(b:ℤ) = half P b := by
      rw [reduce_offset t _ (by change 0 ≤ s+_;omega) (by change s+_ < _;omega)]
      change s+_ = _;omega
    exact ⟨half P b-s,by omega,by omega,true,0,straight_of h (by simpa [side] using e)
      le_rfl (by omega)⟩
  by_cases v0 : s+x < 2*half P b
  · exact ⟨0,le_rfl,by omega,true,s-half P b,straight_of h
      (by simp only [side,if_true,add_zero];change s = _;omega) (by omega) (by omega)⟩
  have e : (t+((b:ℤ)-s))%(b:ℤ) = 0 := by
    rw [rolled t _ (by change _ ≤ s+_;omega) (by change s+_ < _;omega)]
    change s+_-_ = _;omega
  exact ⟨(b:ℤ)-s,by omega,by omega,false,0,straight_of h (by simpa [side] using e)
    le_rfl (by omega)⟩

theorem trim (h : straight P b t x c u) (a : 0 ≤ z) (l : z+y ≤ x) :
    straight P b (t+z) y c (u+z) := by
  obtain ⟨p,v,w⟩ := h
  refine ⟨by omega,by omega,fun m b d => ?_⟩
  rw [add_assoc,w _ (by omega) (by omega),add_assoc u]

theorem simultaneous {b' : ℕ} (a : 0 ≤ x) (h : 0 < b) (e : 0 < b')
    (l : 2*x+2*P.q < half P b) (y : 2*x+2*P.q < half P b') (t u : ℤ) :
    ∃ z, 0 ≤ z ∧ z ≤ 3*x+6*P.q ∧ ∃ c m c' m',
      straight P b (t+z) x c m ∧ straight P b' (u+z) x c' m' := by
  have g := P.wide
  obtain ⟨v,p,q0,c,m,w⟩ := skip h (by omega) l t
  obtain ⟨z,d,r,c',m',s⟩ := skip e a (by omega : x < half P b') (u+v)
  exact ⟨v+z,by omega,by omega,c,m+z,c',m',by simpa [add_assoc] using trim (y:=x) w d (by omega),by rwa [←add_assoc]⟩

end Return.Circles.Placement

/- A three-mark beginning preceded by a blank identifies a
   tile boundary from the projected letters alone. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Paint} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}
variable {c' : Bool}

def tape (P : Plan) (D : Paint) (i : ℕ) (H : ℤ) (c : Bool) (t : ℤ) :=
  tile P D i H c (t/P.q+1) (t%P.q)

theorem continue_at (l : 0 ≤ z) (b0 : t%P.q+z < P.q) :
    tape P D i H c (t+z) = tile P D i H c (t/P.q+1) (t%P.q+z) := by
  have g := P.wide
  have a := Int.emod_nonneg t (by omega : P.q ≠ 0)
  have e := Int.ediv_add_emod t P.q
  obtain ⟨y,p⟩ := split_at (by omega : 0 ≤ t%P.q+z) b0 (t/P.q)
  rw [show P.q*(t/P.q)+(t%P.q+z)=t+z by omega] at y p
  rw [tape,y,p]

theorem marked_next (h : i ∉ F) (a : tape P D i H c (t+1) ∈ F) :
    t%P.q+1 ≤ P.q-6 := by
  have g := P.wide
  have z := ((read_colour h).mp a).2
  have w := last_mark (by omega : 24 ≤ P.q) z
  have d := Int.emod_lt_of_pos t (by omega : 0 < P.q)
  by_cases y : t%P.q+1 = P.q
  · have u : (t+1)%P.q=0 := by rw [←Int.emod_add_emod t P.q 1,y,Int.emod_self]
    omega
  have l := Int.emod_nonneg t (by omega : P.q ≠ 0)
  rw [reduce_offset t 1 (by omega) (by omega)] at w
  exact w.2

theorem alignment (h : i ∉ F)
    (a : tape P D i H c t ∉ F)
    (v : ∀ z : ℤ, 1 ≤ z → z ≤ 3 → tape P D i H c (t+z) ∈ F) :
    t%P.q = 0 := by
  have p := marked_next h (v 1 (by omega) (by omega))
  have y : ∀ z : ℤ, 1 ≤ z → z ≤ 3 →
      owner i (t/P.q+1) ∈ F ∧
      payload P i H c (t/P.q+1) (defaultBit (t/P.q+1)) (D i (t/P.q+1)) (t%P.q+z) := by
    intro z u d
    have l := v z u d
    rw [continue_at (by omega) (by omega)] at l
    exact (read_colour h).mp l
  have e := y 1 (by omega) (by omega)
  apply align _ e.2 (y 2 (by omega) (by omega)).2 (y 3 (by omega) (by omega)).2
  exact fun a0 => a ((read_colour h).mpr ⟨e.1,a0⟩)

theorem identify (h : i ∉ F) (p : j ∉ F) (a : owner i x ∈ F)
    (v : ∀ z, 0 ≤ z → z < P.q →
      (tile P D i H c x z ∈ F ↔ tape P E j G c' (t+z) ∈ F)) :
    t%P.q = 0 ∧ clock x%2 = clock (t/P.q+1)%2 ∧ D i x = E j (t/P.q+1) := by
  have g := P.wide
  have b : tape P E j G c' t ∉ F := by
    have w := v 0 (by omega) (by omega)
    rw [add_zero,read_colour h] at w
    exact fun z => blank_at_zero P (w.mpr z).2
  have y := alignment p b (fun z l m => (v z (by omega) (by omega)).mp
    ((read_colour h).mpr ⟨a,first_four P l (by omega)⟩))
  have w : ∀ z, 0 ≤ z → z < P.q →
      (payload P i H c x (defaultBit x) (D i x) z ↔
        owner j (t/P.q+1) ∈ F ∧ payload P j G c' (t/P.q+1)
          (defaultBit (t/P.q+1)) (E j (t/P.q+1)) z) := by
    intro z l m
    have u := v z l m
    rwa [read_colour h,continue_at l (by omega),y,zero_add,read_colour p,and_iff_right a] at u
  have u := ((w 1 (by omega) (by omega)).mp (first_four P le_rfl (by omega))).1
  refine ⟨y,read_tile (safe_at P i H c x) (safe_at P j G c' (t/P.q+1))
    (p:=phase P i H c x) (y:=phase P j G c' (t/P.q+1))
    (s:=bias (defaultBit x) c) (h:=bias (defaultBit (t/P.q+1)) c') ?_⟩
  exact fun z l m => (w z l m).trans (and_iff_right u)

end Return.Circles.Placement

/- In a long enough common interval, two tiles at the right
   distance force the address on the other wheel to agree. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Paint} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}
variable {c' : Bool}

def parallel (P : Plan) (D E : Paint) (i j : ℕ) (H G : ℤ) (c c' : Bool)
    (t u a : ℤ) (F : Set ℕ) :=
  ∀ z, 0 ≤ z → z ≤ a →
    (tape P D i H c (t+z) ∈ F ↔ tape P E j G c' (u+z) ∈ F)

theorem found_pair (P : Plan) (a : 0 ≤ t) (n : ℕ) :
    ∃ x y, t ≤ P.q*(x-1) ∧ P.q*y ≤ t+reach P.q n ∧
      y=x+jump (2*n) ∧ clock x = 2*n ∧ clock y = 2*n+1 := by
  have g := P.wide
  obtain ⟨x,y,b,e,o,d,f⟩ := ready (by omega : 7 ≤ P.q) (by omega : 0 ≤ t+P.q) n
  rw [mul_add,mul_one] at e
  exact ⟨x,y,by rw [mul_sub,mul_one];omega,by omega,o,
    (clock_correct _).trans (reads d),(clock_correct _).trans (reads f)⟩

theorem at_start (a : 0 ≤ z) (d : z < P.q) :
    tape P D i H c (P.q*(x-1)+z) = tile P D i H c x z := by
  obtain ⟨l,h⟩ := split_at a d (x-1)
  rw [tape,l,h,sub_add_cancel]

theorem read_across (h : i ∉ F) (p : j ∉ F)
    (w : parallel P D E i j H G c c' t u a F)
    (d : t ≤ P.q*(x-1)) (e : P.q*x ≤ t+a) (l : access F (task x)) :
    let v := u+(P.q*(x-1)-t)
    v%P.q=0 ∧ clock x%2 = clock (v/P.q+1)%2 ∧ D i x = E j (v/P.q+1) := by
  apply identify h p (member l)
  intro z b m
  rw [mul_sub,mul_one] at d
  have y := w (P.q*(x-1)-t+z) (by rw [mul_sub,mul_one];omega) (by rw [mul_sub,mul_one];omega)
  rw [show t+(P.q*(x-1)-t+z)=P.q*(x-1)+z by omega,at_start b m,←add_assoc u] at y
  exact y

theorem clock_name (a : 0 < x) (b : clock x%2 = 0)
    (y : clock (x+jump (2*n))%2 = 1) : task x = n := by
  obtain ⟨l,p⟩ := has_rank a.ne'
  have q := positive (2*n)
  obtain ⟨m,h⟩ := has_rank (by omega : x+jump (2*n) ≠ 0)
  have g := (clock_correct _).trans (reads p)
  have z := (clock_correct _).trans (reads h)
  apply identified (j:=m/2) (t:=x)
  · rw [show 2*task x = l by unfold task;omega];exact p
  rw [show 2*(m/2)+1=m by omega];exact h

theorem identify_answer (h : i ∉ F) (p : j ∉ F) (k : 0 ≤ t) (r0 : 0 ≤ u)
    (l : access F n)
    (w : parallel P D E i j H G c c' t u (reach P.q n) F) :
    ∃ x y, task x = n ∧ task y = n ∧ D i x = E j y := by
  obtain ⟨x,y,d,a,b,v,r⟩ := found_pair P k n
  have g := P.wide
  have o := positive (2*n)
  have q := Int.mul_le_mul_of_nonneg_left (by omega : x ≤ y) (by omega : 0 ≤ P.q)
  have ex : task x = n := by unfold task;omega
  have ey : task y = n := by unfold task;omega
  obtain ⟨_,l1,c1⟩ := read_across h p w d (q.trans a) (by rwa [ex])
  obtain ⟨_,l2,_⟩ := read_across h p w
    (show t ≤ P.q*(y-1) by rw [mul_sub,mul_one];rw [mul_sub,mul_one] at d;omega) a
    (by rwa [ey])
  let z := u+(P.q*(x-1)-t)
  have e : (u+(P.q*(y-1)-t))/P.q+1 = z/P.q+1+jump (2*n) := by
    rw [show u+(P.q*(y-1)-t)=z+P.q*jump (2*n) by
      dsimp [z];rw [b,mul_sub,mul_sub,mul_add];omega,
      Int.add_mul_ediv_left _ _ (by omega : P.q ≠ 0)]
    omega
  rw [e] at l2
  have v0 := Int.ediv_nonneg (by dsimp [z];omega : 0 ≤ z) (by omega : 0 ≤ P.q)
  have t0 := clock_name (n:=n) (by omega : 0 < z/P.q+1) (l1.symm.trans (by omega))
    (l2.symm.trans (by omega))
  change D i x = E j (z/P.q+1) at c1
  exact ⟨x,_,ex,t0,c1⟩

end Return.Circles.Placement

/- Words read from arbitrary starting points determine all
   licensed bits and hence exactly the prescribed algebra. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Paint} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}
variable {c' : Bool}

theorem unroll (h : straight P (B i) t a c u) (l : 0 ≤ z) (v : z ≤ a) :
    printed P B D i (t+z) = tape P D i (half P (B i)) c (u+z) := by
  obtain ⟨b,d,p⟩ := h
  rw [printed,p _ l v,in_copy (by omega) (by omega)]
  rfl

theorem matches_on (g : 0 ≤ a) (p : 0 < B i) (p' : 0 < B j)
    (w : 2*a+2*P.q < half P (B i)) (w' : 2*a+2*P.q < half P (B j))
    (z : 4*a+6*P.q ≤ (r:ℤ))
    (e : reading (printed P B D) F r i t = reading (printed P B E) F r j u) :
    ∃ (x y : ℤ) (c c' : Bool), 0 ≤ x ∧ 0 ≤ y ∧
      parallel P D E i j (half P (B i)) (half P (B j)) c c' x y a F := by
  obtain ⟨d,b,l,c,x,c',y,h,k⟩ := simultaneous g p p' w w' t u
  refine ⟨x,y,c,c',h.1,k.1,fun v y0 y1 => ?_⟩
  rw [←unroll h y0 y1,←unroll k y0 y1,add_assoc,add_assoc]
  have g0 : -(r:ℤ) ≤ d+v := by omega
  have g1 : d+v ≤ (r:ℤ) := by omega
  have v0 := signals (M:=printed P B D) (i:=i) (r:=r) (F:=F) (t:=t) (u:=d+v)
  rw [e,signals] at v0
  simpa only [g0,g1,true_and] using v0.symm

def look (P : Plan) (n : ℕ) := (4*reach P.q n+6*P.q).toNat

theorem look_bound (P : Plan) (n : ℕ) :
    4*reach P.q n+6*P.q ≤ (look P n:ℤ) := by
  have g := P.wide
  have l := room (by omega : 7 ≤ P.q) n
  exact (Int.toNat_of_nonneg (by omega : 0 ≤ 4*reach P.q n+6*P.q)).symm.le

theorem column (a : grows B) (P : Plan) (D : Paint) (l : access U n)
    (y0 : ∀ i x, task x = n → (D i x = true ↔ Q i)) :
    visible (printed P B D) U Q := by
  let F := (↑(subject n) : Set ℕ)
  obtain ⟨k,h⟩ := half_large a P (2*reach P.q n+2*P.q)
  obtain ⟨b,o⟩ := no_late (subject n).finite_toSet
  refine ⟨F,look P n,max b k,(subject n).finite_toSet,l.2,fun i p j p' t u e => ?_⟩
  obtain ⟨v,w⟩ := h i (by omega)
  obtain ⟨v',w'⟩ := h j (by omega)
  have g := P.wide
  have l0 := room (by omega : 7 ≤ P.q) n
  obtain ⟨x,y,c,c',f,d,r⟩ := matches_on (by omega : 0 ≤ reach P.q n) v v' w w'
    (look_bound P n) e
  obtain ⟨s1,s2,a1,a2,m⟩ := identify_answer (o _ (by omega)) (o _ (by omega)) f d
    (show access F n from ⟨l.1,Subset.refl _⟩) r
  rw [←y0 _ _ a1,←y0 _ _ a2,m]

theorem given (a : grows B) (P : Plan) (D : Data) (l : access U n) :
    visible (printed P B (fixed D)) U (bit D n) :=
  column a P (fixed D) l (fun _ _ v => by simp only [fixed,bit,v])

theorem reads_exactly (a : grows B) (P : Plan) (D : Data) (U : Set ℕ) (Q : Fact) :
    visible (printed P B (fixed D)) U Q ↔ licensed D U Q :=
  ⟨only_requested a,together (fun _ => given a P D)⟩

theorem every_menu (a : grows B) (P : Plan) (y : Rules L) :
    ∃ D, visible (printed P B (fixed D)) = L := by
  obtain ⟨D,v⟩ := can_list y
  exact ⟨D,funext fun _ => funext fun _ => propext
    ((reads_exactly a ..).trans (exactly_listed y v))⟩

end Return.Circles.Placement

/- Every fixed letter has bounded gaps uniformly in all inputs
   on every sufficiently long wheel. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Paint} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}
variable {c' : Bool}

theorem found_letter (a : 0 ≤ t) (f : access F n) (P : Plan)
    (D : Paint) (i : ℕ) (H : ℤ) (c : Bool) :
    ∃ z, 0 ≤ z ∧ z ≤ reach P.q n ∧ tape P D i H c (t+z) ∈ F := by
  obtain ⟨x,y,w,h,p,k,_⟩ := found_pair P a n
  have g := P.wide
  have o := positive (2*n)
  have l := Int.mul_le_mul_of_nonneg_left (by omega : x ≤ y) (by omega : 0 ≤ P.q)
  have q : task x = n := by unfold task;omega
  refine ⟨P.q*(x-1)+1-t,by omega,by rw [mul_sub,mul_one];omega,?_⟩
  rw [show t+(P.q*(x-1)+1-t)=P.q*(x-1)+1 by omega,at_start (by omega) (by omega)]
  have u := first_four (i:=i) (H:=H) (c:=c) (x:=x) (s:=defaultBit x) (e:=D i x)
    P le_rfl (by omega)
  rw [tile,if_pos u]
  exact member (by rwa [q])

theorem colours (a : grows B) (P : Plan) : ∀ j, ∃ r k : ℕ, ∀ D : Paint, ∀ i > k, ∀ t : ℤ,
    ∃ u, around t r u ∧ printed P B D i u = j := by
  intro j
  let n := Nat.pair (name {j}) 0
  have f : access {j} n := by simp [access,subject,n]
  obtain ⟨k,l⟩ := half_large a P (reach P.q n)
  refine ⟨look P n,k,fun D i h t => ?_⟩
  obtain ⟨v,p⟩ := l i h
  have g := P.wide
  have o := room (by omega : 7 ≤ P.q) n
  obtain ⟨z,b,m,c,x,d⟩ := skip v (by omega) p t
  obtain ⟨u,r,e,y⟩ := found_letter d.1 f P D i (half P (B i)) c
  have := look_bound P n
  exact ⟨t+z+u,by unfold around;omega,by rw [unroll d r e];exact y⟩

theorem every_letter (a : grows B) (P : Plan) (D : Paint) : frequent (printed P B D) := by
  intro j
  obtain ⟨r,k,p⟩ := colours a P j
  exact ⟨r,k,p D⟩

end Return.Circles.Placement

#print axioms Return.Circles.Placement.straight_of
#print axioms Return.Circles.Placement.skip
#print axioms Return.Circles.Placement.trim
#print axioms Return.Circles.Placement.simultaneous
#print axioms Return.Circles.Placement.continue_at
#print axioms Return.Circles.Placement.marked_next
#print axioms Return.Circles.Placement.alignment
#print axioms Return.Circles.Placement.identify
#print axioms Return.Circles.Placement.found_pair
#print axioms Return.Circles.Placement.at_start
#print axioms Return.Circles.Placement.read_across
#print axioms Return.Circles.Placement.clock_name
#print axioms Return.Circles.Placement.identify_answer
#print axioms Return.Circles.Placement.unroll
#print axioms Return.Circles.Placement.matches_on
#print axioms Return.Circles.Placement.look_bound
#print axioms Return.Circles.Placement.column
#print axioms Return.Circles.Placement.given
#print axioms Return.Circles.Placement.reads_exactly
#print axioms Return.Circles.Placement.every_menu
#print axioms Return.Circles.Placement.found_letter
#print axioms Return.Circles.Placement.colours
#print axioms Return.Circles.Placement.every_letter
