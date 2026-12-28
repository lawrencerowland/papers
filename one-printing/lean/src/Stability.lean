import LibrarySize

/- Which prescribed sets of positions are harmless under
   arbitrary recolouring? The criterion is the complement
   of piecewise syndeticity along the late circles. -/
open Set Function
namespace Return.Circles.Geometry
open Track Rates Ordering Exchange
variable {i j k n r m b w : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}

abbrev Mask := ℕ → ℤ → Prop

def clear (K : Mask) (i : ℕ) (t : ℤ) (r : ℕ) :=
  ∀ u, around t r u → ¬ K i u

def thin (K : Mask) :=
  ∀ r, ∃ w k, ∀ i > k, ∀ t, ∃ u, around t w u ∧ clear K i u r

def unchanged (K : Mask) (M N : Script) :=
  ∀ i t, ¬ K i t → M i t = N i t

variable {K : Mask}

theorem simultaneous (h : thin K) (r : ℕ) :
    ∃ w k, ∀ i > k, ∀ j > k, ∀ t u,
      ∃ e, around 0 w e ∧ clear K i (t+e) r ∧ clear K j (u+e) r := by
  obtain ⟨a,k,f⟩ := h r
  obtain ⟨b,l,g⟩ := h (a+r)
  refine ⟨b+a,max k l,fun i c j d t u => ?_⟩
  obtain ⟨x,v,s⟩ := g i (by omega) t
  obtain ⟨y,z,p⟩ := f j (by omega) (u+x-t)
  refine ⟨y-u,by unfold around at *;omega,fun m n => s m ?_,?_⟩
  · unfold around at *;omega
  rwa [show u+(y-u) = y by omega]

theorem can_read (h : thin K) (d : unchanged K M N) (a : visible M U Q) : visible N U Q := by
  obtain ⟨F,r,k,f,l,e⟩ := a
  obtain ⟨w,b,y⟩ := simultaneous h r
  refine ⟨F,w+r,max b k,f,l,fun i g j p t u v => ?_⟩
  obtain ⟨z,c,a1,a2⟩ := y i (by omega) j (by omega) t u
  apply e i (by omega) j (by omega) (t+z) (u+z)
  funext x
  have l1 : -(r:ℤ) ≤ x.val.1 := x.property.1.1
  have l2 : x.val.1 ≤ (r:ℤ) := x.property.1.2
  unfold reading
  rw [d _ _ (a1 _ (by unfold around;omega)),d _ _ (a2 _ (by unfold around;omega)),
      add_assoc,add_assoc]
  unfold around at c
  exact congrFun v ⟨(z+x.val.1,x.val.2),⟨by omega,by omega⟩,x.property.2⟩

theorem harmless (h : thin K) (d : unchanged K M N) : visible M = visible N :=
  funext fun _ => funext fun _ => propext ⟨can_read h d,can_read h (fun _ _ a => (d _ _ a).symm)⟩

end Return.Circles.Geometry

/- If arbitrarily long stretches have bounded gaps between
   permitted positions, one binary question can disappear.
   In the second printing all observers together get only
   eventually constant facts. -/
open Set Function
namespace Return.Circles.Geometry
open Track Rates Ordering Exchange
variable {i j k n r m b w : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}
variable {K : Mask} {d : ℕ → ℕ} {f : ℕ → ℤ}

def patch (K : Mask) (r : ℕ) (d : ℕ → ℕ) (f : ℕ → ℤ) :=
  ∀ n u, around (f n) n u → ¬clear K (d n) u r

theorem thick_part (p : ¬thin K) :
    ∃ r d f, (∀ n, d n+1 < d (n+1)) ∧ patch K r d f := by
  unfold thin at p
  push_neg at p
  obtain ⟨r,h⟩ := p
  choose a b g e using h
  let d : ℕ → ℕ := Nat.rec (a 0 0) (fun n i => a (n+1) (i+1))
  let f : ℕ → ℤ := Nat.rec (g 0 0) (fun n _ => g (n+1) (d n+1))
  refine ⟨r,d,f,fun n => b (n+1) (d n+1),fun n => ?_⟩
  cases n with
  | zero => exact e 0 0
  | succ n => exact e _ _

def active (d : ℕ → ℕ) : Fact := fun i => i ∈ range d

theorem varies (h : ∀ n, d n+1 < d (n+1)) : ¬ simple (active d) := by
  have m : StrictMono d := strictMono_nat_of_lt_succ (fun n => by have := h n;omega)
  rintro ⟨k,b,e⟩
  have w := m.id_le (k+1)
  have q : b := (e (d (k+1)) (by omega)).mp (mem_range_self _)
  obtain ⟨j,a⟩ := (e (d (k+1)+1) (by omega)).mpr q
  rcases le_or_gt j (k+1) with p|p
  · have := m.monotone p;omega
  have : d (k+1+1) ≤ d j := m.monotone p
  have := h (k+1)
  omega

open scoped Classical
noncomputable def before (K : Mask) (d : ℕ → ℕ) (r : ℕ) : Script :=
  fun i t => if active d i ∧ (K i t ∨ clear K i t r) then 0 else 1

noncomputable def after (K : Mask) (d : ℕ → ℕ) (r : ℕ) : Script :=
  fun i t => if active d i ∧ clear K i t r then 0 else 1

theorem outside (K : Mask) (d : ℕ → ℕ) (r : ℕ) :
    unchanged K (before K d r) (after K d r) := by
  intro i t h
  simp [before,after,h]

theorem reads_before (K : Mask) (d : ℕ → ℕ) (r : ℕ) :
    visible (before K d r) {0} (active d) := by
  apply table_iff.mp
  refine ⟨{0},r,0,fun w => ∃ y, signal w y,finite_singleton _,Subset.refl _,fun i _ t => ?_⟩
  constructor
  · rintro ⟨y,v⟩
    have p := (signals.mp v).2.2
    simp [before] at p
    exact p.1
  intro a
  by_cases b : clear K i t r
  · exact ⟨0,signals.mpr ⟨by omega,by omega,by simp [before,a,b]⟩⟩
  unfold clear at b
  push_neg at b
  obtain ⟨u,l,y⟩ := b
  unfold around at l
  exact ⟨u-t,signals.mpr ⟨by omega,by omega,by simp [before,a,y]⟩⟩

theorem after_constant (m : StrictMono d) (p : patch K r d f)
    (h : visible (after K d r) U Q) : simple Q := by
  obtain ⟨F,w,k,_,_,c⟩ := h
  let b := max k (d w)
  have a : ∀ i > b, ∃ t, ∀ u, around t w u → after K d r i u = 1 := by
    intro i l
    by_cases e : active d i
    · obtain ⟨n,rfl⟩ := e
      have y : w < n := m.lt_iff_lt.mp (by dsimp only [b] at l;omega)
      exact ⟨f n,fun u v => by simp [after,p n u (by unfold around at *;omega)]⟩
    exact ⟨0,fun _ _ => by simp [after,e]⟩
  refine ⟨b,Q (b+1),fun i l => ?_⟩
  obtain ⟨t,y⟩ := a _ l
  obtain ⟨u,z⟩ := a _ (Nat.lt_succ_self b)
  apply c i (by dsimp [b] at l;omega) (b+1) (by dsimp [b];omega) t u
  funext x
  have v : -(w:ℤ) ≤ x.val.1 := x.property.1.1
  have v' : x.val.1 ≤ (w:ℤ) := x.property.1.2
  unfold reading
  rw [y _ (by unfold around;omega),z _ (by unfold around;omega)]

end Return.Circles.Geometry

/- An exact test for preservation under arbitrary changes
   confined to a prescribed set. Necessity already follows
   by testing just two symbols and a single observer. -/
open Set Function
namespace Return.Circles.Geometry
open Track Rates Ordering Exchange
variable {i j k n r m b w : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}
variable {K : Mask} {d : ℕ → ℕ} {f : ℕ → ℤ}

def cyclic (B : Budget) (K : Mask) := ∀ i (t : ℤ), K i (t+(B i:ℤ)) ↔ K i t

theorem clear_lift (h : cyclic B K) : clear K i (t+(B i:ℤ)) r ↔ clear K i t r := by
  constructor
  · intro e u v k
    exact e (u+B i) (by unfold around at *;omega) ((h i u).mpr k)
  intro e u v k
  have d := (h i (u-B i)).mp
  rw [sub_add_cancel] at d
  exact e _ (by unfold around at *;omega) (d k)

theorem period_before (h : cyclic B K) : respects B (before K d r) := by
  intro i t
  have p := h i t
  have v := clear_lift (t:=t) (r:=r) (i:=i) h
  unfold before
  split <;> split <;> first | rfl | tauto

theorem period_after (h : cyclic B K) : respects B (after K d r) := by
  intro i t
  have v := clear_lift (t:=t) (r:=r) (i:=i) h
  unfold after
  split <;> split <;> first | rfl | tauto

def binary (M : Script) := ∀ i t, M i t ≤ 1

theorem loss (h : cyclic B K) (p : ¬thin K) :
    ∃ M N Q, respects B M ∧ respects B N ∧ binary M ∧ binary N ∧
      unchanged K M N ∧ visible M {0} Q ∧ ¬simple Q ∧
      ∀ U P, visible N U P ↔ simple P := by
  obtain ⟨r,d,f,v,y⟩ := thick_part p
  have a : StrictMono d := strictMono_nat_of_lt_succ (fun i => by have := v i;omega)
  exact ⟨_,_,_,period_before h,period_after h,
    fun _ _ => by unfold before;split <;> omega,
    fun _ _ => by unfold after;split <;> omega,
    outside K d r,reads_before K d r,varies v,fun _ _ => ⟨after_constant a y,same_finite⟩⟩

theorem stability_iff (h : cyclic B K) :
    thin K ↔ ∀ M N, respects B M → respects B N → unchanged K M N → visible M = visible N := by
  refine ⟨fun b _ _ _ _ e => harmless b e,fun g => by_contra fun a => ?_⟩
  obtain ⟨M,N,Q,m,n,_,_,u,v,q,y⟩ := loss h a
  rw [g M N m n u] at v
  exact q ((y _ _).mp v)

theorem binary_iff (h : cyclic B K) :
    thin K ↔ ∀ M N, respects B M → respects B N → binary M → binary N →
      unchanged K M N → Incl (visible M {0}) (visible N {0}) := by
  refine ⟨fun b _ _ _ _ _ _ e _ => can_read b e,fun g => by_contra fun a => ?_⟩
  obtain ⟨M,N,Q,m,n,f,l,u,v,q,y⟩ := loss h a
  exact q ((y _ _).mp (g M N m n f l u _ v))

end Return.Circles.Geometry

/- The allowed edges are specified in advance by their lower
   endpoint, in the chosen linear drawing of each circle.
   Swaps across the join are unnecessary. We ask whether there
   is a uniform bound on holes, even very infrequently. -/
open Set Function
namespace Return.Circles.Geometry
open Track Rates Ordering Exchange
variable {i j k n r m b w : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}
variable {K : Mask} {d : ℕ → ℕ} {f : ℕ → ℤ}

def net (B : Budget) (K : Mask) :=
  ∃ h : ℕ, ∀ i (t : ℤ), 0 ≤ t → t+h+1 < (B i:ℤ) → ∃ u, t ≤ u ∧ u ≤ t+h ∧ K i u

def nearby_swap (B : Budget) (K : Mask) (M N : Script) :=
  ∀ i, ∃ s : Finset ℤ, proper (B i) s ∧ (∀ t ∈ s, K i t) ∧ swapped (B i) s (M i) (N i)

def omitted (B : Budget) (K : Mask) (i r : ℕ) (t : ℤ) :=
  0 ≤ t ∧ t+r+1 < (B i:ℤ) ∧ ∀ u, t ≤ u → u ≤ t+r → ¬K i u

theorem no_bound (p : ¬net B K) (k h : ℕ) :
    ∃ i > k, ∃ t, omitted B K i h t := by
  obtain ⟨b,l⟩ := ((finite_le_nat k).image B).bddAbove
  unfold net at p
  push_neg at p
  obtain ⟨i,t,a,e,v⟩ := p (b+h)
  have u : k < i := by
    by_contra c
    have := l (mem_image_of_mem B (show i ∈ {i | i ≤ k} from le_of_not_gt c))
    omega
  exact ⟨i,u,t,a,by omega,fun x y z => v x y (by omega)⟩

theorem untouched (p : nearby_swap B K M N) (d : omitted B K i r t)
    (z : 0 ≤ u) (c : u ≤ (r:ℤ)-1) : M i (t+1+u) = N i (t+1+u) := by
  obtain ⟨s,_,l,h⟩ := p i
  obtain ⟨a,b,e⟩ := d
  exact h.2 _ (by omega) (by omega)
    (fun y => e _ (by omega) (by omega) (l _ y))
    (fun y => e _ (by omega) (by omega) (l _ y))

theorem holes_late (p : ¬net B K) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∃ f : ℕ → ℤ, ∀ n, omitted B K (d n) (2*n+1) (f n) := by
  choose a l y v using no_bound p
  let d : ℕ → ℕ := Nat.rec (a 0 1) (fun n i => a i (2*(n+1)+1))
  let f : ℕ → ℤ := Nat.rec (y 0 1) (fun n _ => y (d n) (2*(n+1)+1))
  refine ⟨d,strictMono_nat_of_lt_succ (fun n => l (d n) _),f,fun n => ?_⟩
  cases n with
  | zero => exact v 0 1
  | succ n => exact v _ _

end Return.Circles.Geometry

/- An arbitrarily long run of unavailable edges has a whole
   stretch the editor cannot touch. On one subsequence each
   design can give only countably many different answers. -/
open Set Function
namespace Return.Circles.Geometry
open Track Rates Ordering Exchange
variable {i j k n r m b w : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}
variable {K : Mask} {d : ℕ → ℕ} {f : ℕ → ℤ}
open Cardinal
open scoped Cardinal

def atHoles (M : Script) (d : ℕ → ℕ) (f : ℕ → ℤ) : Record → Fact
  | (s,r,k,I,W),i => if i ≤ k then i ∈ I else copy M s r (d i) (f i+1+r) ∈ W

theorem fixed_record (l : StrictMono d) (h : ∀ n, omitted B K (d n) (2*n+1) (f n))
    (p : nearby_swap B K M N) (w : visible N U Q) :
    Q ∘ d ∈ range (atHoles M d f) := by
  classical
  obtain ⟨F,r,k,V,y,_,a⟩ := table_iff.mpr w
  obtain ⟨s,v⟩ : ∃ s : Finset ℕ, (↑s : Set ℕ) = F := ⟨_,y.coe_toFinset⟩
  subst F
  obtain ⟨W,e⟩ := list_all V
  let b := max k r
  refine ⟨(s,r,b,(Finset.range (b+1)).filter (Q ∘ d),W),funext fun i => propext ?_⟩
  by_cases u : i ≤ b
  · simp [atHoles,u,Nat.lt_succ_iff]
  have z := l.id_le i
  dsimp only [b] at u
  have same : reading M (↑s : Set ℕ) r (d i) (f i+1+r) =
      reading N (↑s : Set ℕ) r (d i) (f i+1+r) := by
    funext x
    have l1 : -(r:ℤ) ≤ x.val.1 := x.property.1.1
    have l2 : x.val.1 ≤ (r:ℤ) := x.property.1.2
    unfold reading
    rw [add_assoc (f i+1),untouched p (h i) (u:=r+x.val.1) (by omega) (by omega)]
  simp only [atHoles,if_neg (show ¬i ≤ b from u),comp_apply,←copy_eq,same,e]
  exact a _ (by omega) _

theorem need_net {J : Type} [Nonempty J] (A : J → Script)
    (w : ∀ Q : Fact, ∃ k N U, nearby_swap B K (A k) N ∧ visible N U Q) :
    net B K ∨ 𝔠 ≤ #J := by
  by_cases b : net B K
  · exact Or.inl b
  right
  obtain ⟨d,a,f,l⟩ := holes_late b
  let V : J × Record → Fact := fun x => atHoles (A x.1) d f x.2
  have z : Surjective V := by
    intro P
    obtain ⟨Q,e⟩ := a.injective.surjective_comp_right (γ:=Prop) P
    obtain ⟨k,N,U,t,y⟩ := w Q
    obtain ⟨r,v⟩ := fixed_record a l t y
    exact ⟨(k,r),v.trans e⟩
  have c : #Fact = 𝔠 := by
    change #(Set ℕ) = _
    rw [Cardinal.mk_set,Cardinal.mk_nat,Cardinal.two_power_aleph0]
  have o : #Record = ℵ₀ := Cardinal.mk_eq_aleph0 _
  have q := Cardinal.mk_le_of_surjective z
  rw [c,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,o,
      Cardinal.mul_eq_max_of_aleph0_le_right (Cardinal.mk_ne_zero _) le_rfl] at q
  exact (le_max_iff.mp q).resolve_right Cardinal.aleph0_lt_continuum.not_le

end Return.Circles.Geometry

#print axioms Return.Circles.Geometry.simultaneous
#print axioms Return.Circles.Geometry.can_read
#print axioms Return.Circles.Geometry.harmless
#print axioms Return.Circles.Geometry.thick_part
#print axioms Return.Circles.Geometry.varies
#print axioms Return.Circles.Geometry.outside
#print axioms Return.Circles.Geometry.reads_before
#print axioms Return.Circles.Geometry.after_constant
#print axioms Return.Circles.Geometry.clear_lift
#print axioms Return.Circles.Geometry.period_before
#print axioms Return.Circles.Geometry.period_after
#print axioms Return.Circles.Geometry.loss
#print axioms Return.Circles.Geometry.stability_iff
#print axioms Return.Circles.Geometry.binary_iff
#print axioms Return.Circles.Geometry.no_bound
#print axioms Return.Circles.Geometry.untouched
#print axioms Return.Circles.Geometry.holes_late
#print axioms Return.Circles.Geometry.fixed_record
#print axioms Return.Circles.Geometry.need_net
