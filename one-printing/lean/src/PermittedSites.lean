import Deciphering
import InvariantSets

/- The list of mutable pairs depends only on the prescribed
   lengths and the layout. Each full tile contributes one. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Paint} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}
variable {c' : Bool}

def site (P : Plan) (i b : ℕ) (c : Bool) (x : ℤ) :=
  origin P b c x + slotAt P i (half P b) c x

def locations (P : Plan) (i b : ℕ) :=
  ((Finset.univ : Finset Bool) ×ˢ Finset.Ico 1 (count P b + 1)).image
    fun v => site P i b v.1 v.2

theorem sites : t ∈ locations P i b ↔ ∃ c x, valid P b x ∧ site P i b c x = t := by
  constructor
  · rintro h
    obtain ⟨⟨c,x⟩,e,rfl⟩ := Finset.mem_image.mp h
    have p : 1 ≤ x ∧ x < count P b + 1 := Finset.mem_Ico.mp (Finset.mem_product.mp e).2
    exact ⟨c,x,⟨p.1,by omega⟩,rfl⟩
  rintro ⟨c,x,⟨a,p⟩,rfl⟩
  exact Finset.mem_image.mpr ⟨(c,x),Finset.mem_product.mpr
    ⟨Finset.mem_univ _,Finset.mem_Ico.mpr ⟨a,show x < count P b+1 by omega⟩⟩,rfl⟩

theorem site_count (v : 0 < b) (w : (b:ℤ) < P.q ∨ (b:ℤ) ≤ P.q*k) :
    (locations P i b).card ≤ k := by
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Int.card_Ico,add_sub_cancel_right]
  have h := sizes P v
  have g := P.wide
  have p : 2*count P b ≤ (k:ℤ) := by
    apply Int.le_of_mul_le_mul_left _ (by omega : 0 < P.q)
    have y : P.q*(2*count P b) = 2*half P b := mul_left_comm _ _ _
    by_cases z : (b:ℤ) < P.q
    · have : count P b = 0 := by
        have l : count P b < 1 :=
          (Int.ediv_lt_iff_lt_mul (by omega : 0 < 2*P.q)).mpr (by rw [one_mul];omega)
        omega
      rw [this,mul_zero,mul_zero]
      exact Int.mul_nonneg (by omega) (by omega)
    exact y.le.trans (h.2.2.1.le.trans (w.resolve_left z))
  have := Int.toNat_of_nonneg h.1
  rw [show (Finset.univ : Finset Bool).card = 2 by decide]
  omega

theorem unique_tile (a : valid P b x) (p : valid P b y)
    (u0 : 0 ≤ u) (u1 : u < P.q) (v0 : 0 ≤ v) (v1 : v < P.q)
    (e : origin P b c x+u=origin P b c' y+v) :
    c=c' ∧ x=y ∧ u=v := by
  have w := in_side (c:=c) a u0 u1
  rw [e,in_side p v0 v1] at w
  subst c'
  obtain ⟨o,l⟩ := point_coords (c:=c) a u0 u1
  obtain ⟨d,r⟩ := point_coords (c:=c) p v0 v1
  rw [e] at o l
  exact ⟨rfl,o.symm.trans d,l.symm.trans r⟩

theorem location_bounds (v : valid P b x) (c : Bool) (i : ℕ) :
    P.a+20 ≤ site P i b c x ∧ site P i b c x+P.a+10 ≤ 2*half P b := by
  have l := room_at P i (half P b) c x
  have g := block_bounds v c
  unfold site;omega

theorem proper_list (h : 0 < b) (P : Plan) (i : ℕ) : proper b (locations P i b) := by
  constructor
  · intro t v
    obtain ⟨c,x,d,rfl⟩ := sites.mp v
    have := location_bounds d c i
    have := sizes P h
    omega
  intro t a u p l
  obtain ⟨c,x,v,rfl⟩ := sites.mp a
  obtain ⟨c',y,w,rfl⟩ := sites.mp p
  have e := room_at P i (half P b) c x
  have m := room_at P i (half P b) c' y
  unfold site at *
  by_contra z
  obtain ⟨rfl,rfl,d⟩ := unique_tile (c:=c) (c':=c') v w
    (by omega : 0 ≤ slotAt P i (half P b) c x+1) (by omega)
    (by omega : 0 ≤ slotAt P i (half P b) c' y) (by omega) (by omega)
  omega

end Return.Circles.Placement

/- Only the selected pair changes in each tile. Changing its
   answer exchanges its two entries. This holds for any two
   data arrays, using the very same list of possible swaps. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Paint} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}
variable {c' : Bool}

theorem differ (a : 0 ≤ t) (e : flat P D i b t ≠ flat P E i b t) :
    ∃ c x, valid P b x ∧ D i x ≠ E i x ∧ in_pair (site P i b c x) t := by
  by_cases l : t < 2*half P b
  · obtain ⟨c,x,z,v,p,w,rfl⟩ := locate a l
    rw [at_tile v p w,at_tile v p w] at e
    refine ⟨c,x,v,fun h => e (by simp only [tile,h]),?_⟩
    by_contra h
    have y : ¬in_pair (slotAt P i (half P b) c x) z := by
      unfold in_pair site at *;omega
    apply e
    unfold tile
    apply if_congr _ rfl rfl
    exact away y
  exact (e (by simp [flat,l])).elim

theorem switch_tile (v : valid P b x) (D E : Paint) (i : ℕ) (c : Bool) :
    let t := site P i b c x
    (flat P D i b t = flat P E i b t ∧ flat P D i b (t+1) = flat P E i b (t+1)) ∨
    (flat P D i b t = flat P E i b (t+1) ∧ flat P D i b (t+1) = flat P E i b t) := by
  let d := slotAt P i (half P b) c x
  have a : safe P.q d := safe_at P i (half P b) c x
  have l := a.1
  have w := a.2
  dsimp only [site]
  rw [add_assoc,at_tile v (by omega : 0 ≤ d) (by omega),
      at_tile v (by omega : 0 ≤ d) (by omega),
      at_tile v (by omega : 0 ≤ d+1) (by omega),at_tile v (by omega : 0 ≤ d+1) (by omega)]
  by_cases e : D i x = E i x
  · left;simp only [tile,e,and_self]
  obtain ⟨u,m⟩ := across (p:=phase P i (half P b) c x) (n:=clock x)
    (s:=bias (defaultBit x) c) a e
  right
  unfold tile
  constructor
  · apply if_congr _ rfl rfl;exact u
  apply if_congr _ rfl rfl;exact m

theorem adjacent_only (h : 0 < B i) (P : Plan) (D E : Paint) :
    swapped (B i) (locations P i (B i)) (printed P B D i) (printed P B E i) := by
  constructor
  · intro t a
    obtain ⟨z,b⟩ := (proper_list h P i).1 _ a
    obtain ⟨c,x,p,rfl⟩ := sites.mp a
    simp only [printed,Int.emod_eq_of_lt z (by omega : site P i (B i) c x < (B i:ℤ)),
      Int.emod_eq_of_lt (by omega : 0 ≤ site P i (B i) c x + 1) b]
    exact switch_tile p D E i c
  intro t v c l e
  simp only [printed,Int.emod_eq_of_lt v c]
  by_contra no
  obtain ⟨w,x,y,_,d⟩ := differ v no
  have a : site P i (B i) w x ∈ locations P i (B i) := sites.mpr ⟨w,x,y,rfl⟩
  rcases d with rfl|rfl
  · exact l a
  apply e
  rwa [add_sub_cancel_right]

end Return.Circles.Placement

/- The bijection used to compare word counts exchanges the
   starts near a changed pair with the corresponding starts in
   the other copy. The physical operation on letters remains
   just the adjacent swaps proved above. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Paint} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}
variable {c' : Bool}

def linked (P : Plan) (D E : Paint) (i b : ℕ) (t u : ℤ) :=
  ∃ c x z, valid P b x ∧ D i x ≠ E i x ∧
    -(P.a:ℤ) ≤ z ∧ z ≤ 1 ∧ t = site P i b c x+z ∧ u = site P i b (!c) x+z

theorem invert (v : linked P D E i b t u) : linked P D E i b u t := by
  obtain ⟨c,x,z,g,h,a,l,rfl,rfl⟩ := v
  exact ⟨!c,x,z,g,h,a,l,rfl,by simp⟩

theorem near_site (a : -(P.a:ℤ) ≤ z) (l : z ≤ P.a+1) (i : ℕ) (H : ℤ)
    (c : Bool) (x : ℤ) :
    0 ≤ slotAt P i H c x+z ∧ slotAt P i H c x+z < P.q := by
  have := room_at P i H c x;omega

theorem consistent (h : linked P D E i b t u) (l : linked P D E i b t v) : u=v := by
  obtain ⟨c,x,z,g,_,a,w,rfl,rfl⟩ := h
  obtain ⟨c',y,d,j,_,p,f,m,rfl⟩ := l
  obtain ⟨l1,l2⟩ := near_site a (by omega) i (half P b) c x
  obtain ⟨l3,l4⟩ := near_site p (by omega) i (half P b) c' y
  simp only [site,add_assoc] at m
  obtain ⟨rfl,rfl,y⟩ := unique_tile g j l1 l2 l3 l4 m
  rw [add_left_cancel y]

theorem legal (v : 0 < b) (h : linked P D E i b t u) :
    0 ≤ t ∧ t+P.a < (b:ℤ) := by
  obtain ⟨c,x,z,g,_,a,w,rfl,_⟩ := h
  have := location_bounds g c i
  have := sizes P v
  omega

theorem transfer_mark (h : valid P b x) (v : D i x ≠ E i x)
    (a : -(P.a:ℤ) ≤ z) (l : z ≤ P.a+1) (c : Bool) :
    flat P D i b (site P i b c x+z) = flat P E i b (site P i b (!c) x+z) := by
  obtain ⟨b1,b2⟩ := near_site a l i (half P b) c x
  obtain ⟨d1,d2⟩ := near_site a l i (half P b) (!c) x
  simp only [site,add_assoc,at_tile h b1 b2,at_tile h d1 d2,tile]
  apply if_congr _ rfl rfl
  exact partner P v i (half P b) c x _ a l

theorem linked_words (b0 : 0 < b) (h : linked P D E i b t u)
    (p : 0 ≤ y) (q : y ≤ (P.a:ℤ)) :
    flat P D i b ((t+y)%(b:ℤ)) = flat P E i b ((u+y)%(b:ℤ)) := by
  have a := legal b0 h
  have e := legal b0 (invert h)
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ t+y) (by omega : t+y < (b:ℤ)),
      Int.emod_eq_of_lt (by omega : 0 ≤ u+y) (by omega : u+y < (b:ℤ))]
  obtain ⟨c,x,z,g,v,f,l,rfl,rfl⟩ := h
  rw [add_assoc,add_assoc]
  exact transfer_mark g v (by omega) (by omega) _

end Return.Circles.Placement

/- The cyclic word at an unaffected start is unchanged even
   across the join. All other starts are matched in pairs. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Paint} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}
variable {c' : Bool}

theorem crossing (t : Starts b) (a : 0 ≤ y) (p : y ≤ (P.a:ℤ))
    (e : flat P D i b ((t.val+y)%(b:ℤ)) ≠ flat P E i b ((t.val+y)%(b:ℤ))) :
    ∃ u, linked P D E i b t.val u := by
  have l := t.property
  have b0 : 0 < (b:ℤ) := by omega
  obtain ⟨c,x,v,g,w⟩ := differ (Int.emod_nonneg _ b0.ne') e
  have m := location_bounds v c i
  have f := sizes P (by omega : 0 < b)
  unfold in_pair at w
  have r : t.val+y < (b:ℤ) := by
    by_contra j
    have u := rolled t.val y (p:=(b:ℤ)) (by rw [Int.emod_eq_of_lt l.1 l.2];omega)
      (by rw [Int.emod_eq_of_lt l.1 l.2];omega)
    rw [Int.emod_eq_of_lt l.1 l.2] at u
    omega
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ t.val+y) r] at w
  let z := t.val-site P i b c x
  exact ⟨_,c,x,z,v,g,by dsimp [z];omega,by dsimp [z];omega,by dsimp [z];omega,rfl⟩

def couple (P : Plan) (D E : Paint) (i b : ℕ) (t u : ℤ) :=
  linked P D E i b t u ∨ (t=u ∧ ¬ ∃ v, linked P D E i b t v)

theorem reverse (h : couple P D E i b t u) : couple P D E i b u t := by
  rcases h with h|⟨rfl,p⟩
  · exact Or.inl (invert h)
  exact Or.inr ⟨rfl,p⟩

theorem unique (h : couple P D E i b t u) (l : couple P D E i b t v) : u=v := by
  rcases h with h|⟨rfl,p⟩ <;> rcases l with l|⟨rfl,q⟩
  · exact consistent h l
  · exact (q ⟨_,h⟩).elim
  · exact (p ⟨_,l⟩).elim
  rfl

theorem next_start (P : Plan) (D E : Paint) (i b : ℕ) (t : Starts b) :
    ∃ u : Starts b, couple P D E i b t.val u.val := by
  by_cases h : ∃ u, linked P D E i b t.val u
  · obtain ⟨u,a⟩ := h
    have d := legal (by omega : 0 < b) (invert a)
    exact ⟨⟨u,d.1,by omega⟩,Or.inl a⟩
  exact ⟨t,Or.inr ⟨rfl,h⟩⟩

theorem short_counts (P : Plan) (B : Budget) (D E : Paint) (h : ∀ i, R0 i ≤ P.a) :
    same_decks B R0 (printed P B D) (printed P B E) := by
  intro i
  choose f v using next_start P D E i (B i)
  have d : LeftInverse f f :=
    fun t => Subtype.ext (unique (v _) (reverse (v t)))
  let w : Equiv.Perm (Starts (B i)) := ⟨f,f,d,d⟩
  refine ⟨w,fun t y a b => ?_⟩
  have r := h i
  unfold printed
  change _ = flat P E i (B i) (((f t).val+y)%(B i:ℤ))
  rcases v t with l|⟨m,l⟩
  · exact linked_words (by omega) l a (by omega)
  rw [←m]
  exact by_contra fun e => l (crossing t a (by omega) e)

end Return.Circles.Placement

/- The designer need not be allowed a regular grid. In any
   sufficiently long window one permitted edge is enough.
   The spacing may vary arbitrarily from wheel to wheel. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}
variable {c' : Bool}

def legalPlan (B C R0 : Budget) (K : Mask) (P : Plan) :=
  (∀ i, R0 i ≤ P.a) ∧ (∀ i, (locations P i (B i)).card ≤ C i) ∧
  (∀ i, ∀ t ∈ locations P i (B i), K i t)

theorem choose_edge (h : net B K) (n : ℕ) :
    ∃ (b : ℕ) (f : ℕ → ℤ → ℤ),
      (∀ i t, (n:ℤ)+20 ≤ f i t ∧ f i t ≤ n+20+b) ∧
      ∀ i (t : ℤ), 0 ≤ t → t+(n:ℤ)+20+b+1 < (B i:ℤ) → K i (t+f i t) := by
  obtain ⟨b,w⟩ := h
  have p : ∀ i (t : ℤ), ∃ u : ℤ, (n:ℤ)+20 ≤ u ∧ u ≤ n+20+b ∧
      (0 ≤ t → t+(n:ℤ)+20+b+1 < (B i:ℤ) → K i (t+u)) := by
    intro i t
    by_cases a : 0 ≤ t ∧ t+(n:ℤ)+20+b+1 < (B i:ℤ)
    · obtain ⟨v,g,e,y⟩ := w i (t+n+20) (by omega) a.2
      exact ⟨v-t,by omega,by omega,fun _ _ => by rwa [show t+(v-t)=v by omega]⟩
    exact ⟨n+20,le_rfl,by omega,fun l y => (a ⟨l,y⟩).elim⟩
  choose f a c d using p
  exact ⟨b,f,fun i t => ⟨a i t,c i t⟩,d⟩

theorem fitting_plan (d : ∀ i, 0 < B i) (a : conditions B C R0) (l : net B K) :
    ∃ P : Plan, legalPlan B C R0 K P := by
  obtain ⟨_,⟨n,v⟩,p⟩ := a
  obtain ⟨b,f,c,h⟩ := choose_edge l n
  obtain ⟨q,y,w⟩ := choose_width p (2*n+b+40)
  let P : Plan := ⟨q,n,by omega,f,fun i t => by have := c i t;omega⟩
  refine ⟨P,v,fun i => site_count (d i) (w i),?_⟩
  intro i t e
  obtain ⟨s,x,g,rfl⟩ := sites.mp e
  have p1 := sizes P (d i)
  obtain ⟨a1,a2⟩ := block_bounds g s
  change origin P (B i) s x + q ≤ _ at a2
  exact h i (origin P (B i) s x) a1 (by omega)

def uniform (B C R0 : Budget) (K : Mask) :=
  ∃ P : Plan, legalPlan B C R0 K P ∧
    (∀ i, proper (B i) (locations P i (B i))) ∧
    recurring (fun D => printed P B (fixed D)) ∧
    (∀ D, respects B (printed P B (fixed D)) ∧ primitive B (printed P B (fixed D))) ∧
    (∀ i t, ∃ n, ∀ D E, D n i = E n i → printed P B (fixed D) i t = printed P B (fixed E) i t) ∧
    (∀ D E i, swapped (B i) (locations P i (B i)) (printed P B (fixed D) i) (printed P B (fixed E) i)) ∧
    (∀ D E, same_decks B R0 (printed P B (fixed D)) (printed P B (fixed E))) ∧
    (∀ D U Q, visible (printed P B (fixed D)) U Q ↔ licensed D U Q) ∧
    (∀ L, Rules L → ∃ D, visible (printed P B (fixed D)) = L)

theorem one_plan (d : ∀ i, 0 < B i) (a : conditions B C R0) (l : net B K) :
    uniform B C R0 K := by
  obtain ⟨P,g⟩ := fitting_plan d a l
  exact ⟨P,g,fun i => proper_list (d i) _ _,by
      intro j
      obtain ⟨n,k,v⟩ := colours a.1 P j
      exact ⟨n,k,fun D => v (fixed D)⟩,
    fun D => ⟨wraps P B _,least P B _⟩,by
      intro i t
      obtain ⟨x,v⟩ := local_input P B i t
      exact ⟨task x,fun D E e => v (fixed D) (fixed E) e⟩,
    fun D E i => adjacent_only (d i) _ (fixed D) (fixed E),
    fun D E => short_counts _ _ _ _ g.1,reads_exactly a.1 P,
    fun _ u => every_menu a.1 P u⟩

end Return.Circles.Placement

/- Simultaneous control of the lengths, inspection windows,
   permitted positions and number of disjoint neighbouring swaps.
   The weak condition asks for a single reader's algebra. -/
open Set Function
namespace Return.Circles.Placement
open Track Rates Ordering Exchange Geometry
variable {i j k n r m b w : ℕ} {q t u v x y p d a g z : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {Q : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {s e h l : Bool}
variable {P : Plan} {c : Bool} {H G : ℤ}
variable {c' : Bool}
open Cardinal Algebra
open scoped Cardinal
variable {J : Type}

def families (J : Type) (B C R0 : Budget) (K : Mask) :=
  ∃ (A : J → Script) (S : ℕ → Finset ℤ),
    (∀ j, respects B (A j) ∧ primitive B (A j) ∧ frequent (A j)) ∧
    (∀ i, proper (B i) (S i) ∧ (S i).card ≤ C i ∧ ∀ t ∈ S i, K i t) ∧
    ∀ T, Allowed T → ∃ j N, respects B N ∧ primitive B N ∧ frequent N ∧
      (∀ i, swapped (B i) (S i) (A j i) (N i)) ∧ same_decks B R0 (A j) N ∧ relative B N = T

def lax (J : Type) (B C R0 : Budget) (K : Mask) :=
  ∃ A : J → Script, ∀ M, ∃ j N, respects B N ∧ follows B C R0 (A j) N ∧
    nearby_swap B K (A j) N ∧ visible N {0} = visible M {0}

theorem fewer_demands (d : ∀ i, 0 < B i) (a : families J B C R0 K) : lax J B C R0 K := by
  obtain ⟨A,S,_,g,h⟩ := a
  refine ⟨A,fun M => ?_⟩
  obtain ⟨j,N,l,_,_,e,b,v⟩ := h _ (allowed_image (necessary M))
  exact ⟨j,N,l,⟨prefix_present d b,fun i => spares (e i) (g i).2.1⟩,
    fun i => ⟨S i,(g i).1,(g i).2.2,e i⟩,
    congrFun (((relative_iff d l).mp v).trans (up_down (necessary M))) _⟩

def feasible (J : Type) (B C R0 : Budget) (K : Mask) :=
  grows B ∧ ((conditions B C R0 ∧ net B K) ∨ 𝔠 ≤ #J)

theorem demand [Nonempty J] (d : ∀ i, 0 < B i) (a : lax J B C R0 K) :
    feasible J B C R0 K := by
  obtain ⟨A,p⟩ := a
  have s : supplies J B C R0 := by
    refine ⟨A,fun M => ?_⟩
    obtain ⟨j,N,l,w,_,b⟩ := p M
    exact ⟨j,N,l,w,b⟩
  obtain ⟨g,h⟩ := weak_bound d s
  refine ⟨g,or_iff_not_imp_right.mpr fun v => ⟨h.resolve_right v,?_⟩⟩
  refine (need_net A ?_).resolve_right v
  intro Q
  obtain ⟨M,hq⟩ := any_request Q
  obtain ⟨j,N,_,_,e,b⟩ := p M
  exact ⟨j,N,{0},e,by rwa [b]⟩

theorem universal_template [Nonempty J] (d : ∀ i, 0 < B i)
    (a : conditions B C R0) (h : net B K) : families J B C R0 K := by
  obtain ⟨P,l,f,_,w,_,s,b,_,y⟩ := one_plan d a h
  let D : Data := fun _ _ => false
  obtain ⟨j⟩ := ‹Nonempty J›
  refine ⟨fun _ => printed P B (fixed D),fun i => locations P i (B i),
    fun _ => ⟨(w D).1,(w D).2,every_letter a.1 P (fixed D)⟩,
    fun i => ⟨f i,l.2.1 i,l.2.2 i⟩,fun T u => ?_⟩
  obtain ⟨E,v⟩ := y _ (pull_rules u)
  exact ⟨j,printed P B (fixed E),(w E).1,(w E).2,every_letter a.1 P (fixed E),s D E,b D E,
    (relative_iff d (w E).1).mpr v⟩

theorem empty_plan (d : ∀ i, 0 < B i) (h : grows B) (y : 𝔠 ≤ #J) :
    families J B C R0 K := by
  have v : #Script = 𝔠 := by
    unfold Script
    simp only [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.mk_int,Cardinal.mk_nat,
      Cardinal.aleph0_power_aleph0,Cardinal.continuum_power_aleph0]
  have e : #Script ≤ #J := v.le.trans y
  obtain ⟨w⟩ : Nonempty (Script ↪ J) := e
  let A := fun j => repack 0 B (invFun w j)
  have a : ∀ j, respects B (A j) ∧ primitive B (A j) ∧ frequent (A j) :=
    fun _ => ⟨periodic _ _ _,shortest (by simp) _ _,letters_late (by simp) h _⟩
  refine ⟨A,fun _ => ∅,a,fun i => by simp [proper],fun T u => ?_⟩
  obtain ⟨M,_,l⟩ := (characterisation h).mpr (pull_rules u)
  refine ⟨w M,A (w M),(a _).1,(a _).2.1,(a _).2.2,
    fun _ => by simp [swapped],fun _ => ⟨Equiv.refl _,fun _ _ _ _ => rfl⟩,
    (relative_iff d (a _).1).mpr ?_⟩
  dsimp only [A]
  rw [leftInverse_invFun w.injective M,same_facts h,l]

theorem exact [Nonempty J] (d : ∀ i, 0 < B i) :
    families J B C R0 K ↔ feasible J B C R0 K := by
  refine ⟨fun a => demand d (fewer_demands d a),?_⟩
  rintro ⟨h,⟨a,l⟩|y⟩
  · exact universal_template d a l
  exact empty_plan d h y

theorem sufficient [Nonempty J] (d : ∀ i, 0 < B i) :
    lax J B C R0 K ↔ families J B C R0 K :=
  ⟨fun a => (exact d).mpr (demand d a),fewer_demands d⟩

theorem one_exact (d : ∀ i, 0 < B i) :
    families Unit B C R0 K ↔ conditions B C R0 ∧ net B K := by
  have j : #(Unit) < 𝔠 := Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum
  rw [exact d]
  exact ⟨fun a => a.2.resolve_right j.not_le,fun a => ⟨a.1.1,Or.inl a⟩⟩

end Return.Circles.Placement

#print axioms Return.Circles.Placement.sites
#print axioms Return.Circles.Placement.site_count
#print axioms Return.Circles.Placement.unique_tile
#print axioms Return.Circles.Placement.location_bounds
#print axioms Return.Circles.Placement.proper_list
#print axioms Return.Circles.Placement.differ
#print axioms Return.Circles.Placement.switch_tile
#print axioms Return.Circles.Placement.adjacent_only
#print axioms Return.Circles.Placement.invert
#print axioms Return.Circles.Placement.near_site
#print axioms Return.Circles.Placement.consistent
#print axioms Return.Circles.Placement.legal
#print axioms Return.Circles.Placement.transfer_mark
#print axioms Return.Circles.Placement.linked_words
#print axioms Return.Circles.Placement.crossing
#print axioms Return.Circles.Placement.reverse
#print axioms Return.Circles.Placement.unique
#print axioms Return.Circles.Placement.next_start
#print axioms Return.Circles.Placement.short_counts
#print axioms Return.Circles.Placement.choose_edge
#print axioms Return.Circles.Placement.fitting_plan
#print axioms Return.Circles.Placement.one_plan
#print axioms Return.Circles.Placement.fewer_demands
#print axioms Return.Circles.Placement.demand
#print axioms Return.Circles.Placement.universal_template
#print axioms Return.Circles.Placement.empty_plan
#print axioms Return.Circles.Placement.exact
#print axioms Return.Circles.Placement.sufficient
#print axioms Return.Circles.Placement.one_exact
