import Rotations

/- Powersets modulo finite sets. A point of the disjoint union
   records its circle and its position on that circle. -/
open Set Function
namespace Return.Circles.Algebra
open Track Rates Ordering Inspection
variable {i j k n r : ℕ} {d t z : ℤ} {U F : Set ℕ}
variable {B R0 : Budget} {M N : Script} {P Q : Fact} {L : Menu}
variable {X Y : Type} {A C E H : X → Prop}

def diff (A C : X → Prop) : Set X := {x | ¬(A x ↔ C x)}

def finiteDifference (X : Type) : Setoid (X → Prop) where
  r A C := (diff A C).Finite
  iseqv := by
    refine ⟨fun A => ?_,fun {A C} h => ?_,fun {A C E} h g => ?_⟩
    · simp [diff]
    · exact h.subset (fun _ v w => v w.symm)
    apply (h.union g).subset
    intro x v
    by_cases p : A x ↔ C x
    · exact Or.inr (fun e => v (p.trans e))
    exact Or.inl p

abbrev Germ (X : Type) := Quotient (finiteDifference X)
def germ (A : X → Prop) : Germ X := Quotient.mk _ A

theorem same_class : germ A = germ C ↔ (diff A C).Finite :=
  ⟨fun e => Quotient.exact e,fun h => Quotient.sound h⟩

def complement : Germ X → Germ X :=
  Quotient.map (sa:=finiteDifference X) (sb:=finiteDifference X)
    (fun A x => ¬A x) fun _ _ h =>
      Set.Finite.subset (show (diff _ _).Finite from h) (fun _ v w => v (not_congr w))

def meet : Germ X → Germ X → Germ X :=
  Quotient.map₂ (sa:=finiteDifference X) (sb:=finiteDifference X) (sc:=finiteDifference X)
    (fun A C x => A x ∧ C x) (by
      intro A C p E H q
      have h : (diff A C).Finite := p
      have e : (diff E H).Finite := q
      apply (h.union e).subset
      intro x v
      by_cases z : A x ↔ C x
      · exact Or.inr (fun w => v (and_congr z w))
      exact Or.inl z)

abbrev Place (B : Budget) := Σ i : ℕ, Starts (B i)

theorem late {A C : Place B → Prop} : germ A = germ C ↔
    ∃ k, ∀ i > k, ∀ t, A ⟨i,t⟩ ↔ C ⟨i,t⟩ := by
  rw [same_class]
  constructor
  · intro h
    obtain ⟨k,a⟩ := (h.image Sigma.fst).bddAbove
    exact ⟨k,fun i v t => by_contra fun p =>
      v.not_le (a (mem_image_of_mem _ (show (⟨i,t⟩ : Place B) ∈ diff A C from p)))⟩
  rintro ⟨k,h⟩
  let f := fun i => range (fun t : Starts (B i) => (⟨i,t⟩ : Place B))
  have g : (⋃ i ∈ {i | i ≤ k}, f i).Finite :=
    (finite_le_nat k).biUnion (fun _ _ => finite_range _)
  apply g.subset
  rintro ⟨i,t⟩ p
  exact mem_iUnion₂.mpr ⟨i,le_of_not_gt (fun a => p (h i a t)),t,rfl⟩

theorem late_index : germ P = germ Q ↔ ∃ k, ∀ i > k, P i ↔ Q i := by
  rw [same_class]
  constructor
  · intro h
    obtain ⟨k,e⟩ := h.bddAbove
    exact ⟨k,fun _ d => by_contra fun a => d.not_le (e a)⟩
  rintro ⟨k,h⟩
  exact (finite_le_nat k).subset (fun i v => le_of_not_gt (fun e => v (h i e)))

end Return.Circles.Algebra

/- The fixed algebra of the rotation consists of the classes of
   unions of complete cycles. We work with the actual quotient. -/
open Set Function
namespace Return.Circles.Algebra
open Track Rates Ordering Inspection
variable {i j k n r : ℕ} {d t z : ℤ} {U F : Set ℕ}
variable {B R0 : Budget} {M N : Script} {P Q : Fact} {L : Menu}
variable {X Y : Type} {A C E H : X → Prop}
variable {D E0 : Place B → Prop} {g : Germ (Place B)} {G H0 : Germ ℕ}

def move (B : Budget) (d : ℤ) (x : Place B) : Place B :=
  ⟨x.1,(turn (B x.1)).go x.2 d⟩

def act (B : Budget) (d : ℤ) : Germ (Place B) → Germ (Place B) :=
  Quotient.map (sa:=finiteDifference _) (sb:=finiteDifference _) (fun D => D ∘ move B d)
    (by
      intro D E0 h
      obtain ⟨k,a⟩ := late.mp (Quotient.sound h)
      exact Quotient.exact (late.mpr ⟨k,fun i l t => a i l ((turn (B i)).go t d)⟩))

theorem composition (d z : ℤ) (g : Germ (Place B)) : act B d (act B z g) = act B (d+z) g := by
  induction g using Quotient.inductionOn with
  | h D =>
    change germ ((D ∘ move B z) ∘ move B d) = germ (D ∘ move B (d+z))
    apply congrArg germ
    funext w
    simp only [comp_apply,move,(turn _).add]

def raised (B : Budget) (P : Fact) : Place B → Prop := fun x => P x.1

def liftIndex (B : Budget) : Germ ℕ → Germ (Place B) :=
  Quotient.map (sa:=finiteDifference _) (sb:=finiteDifference _) (raised B) (by
    intro P Q h
    obtain ⟨k,a⟩ := late_index.mp (Quotient.sound h)
    exact Quotient.exact (late.mpr ⟨k,fun i l _ => a i l⟩))

def first (h : ∀ i, 0 < B i) (i : ℕ) : Starts (B i) := ⟨0,le_rfl,by have := h i;omega⟩

theorem faithful (h : ∀ i, 0 < B i) : Injective (liftIndex B) := by
  intro p q
  induction p using Quotient.inductionOn with | h P =>
    induction q using Quotient.inductionOn with | h Q =>
      intro l
      obtain ⟨k,a⟩ := late.mp (show germ (raised B P) = germ (raised B Q) from l)
      exact late_index.mpr ⟨k,fun i b => a i b (first h i)⟩

theorem still (G : Germ ℕ) (d : ℤ) : act B d (liftIndex B G) = liftIndex B G := by
  induction G using Quotient.inductionOn with | h => rfl

theorem around {b : ℕ} (V : Starts b → Prop)
    (w : ∀ x, V ((turn b).go x 1) ↔ V x) (x y : Starts b) : V y ↔ V x := by
  have a : ∀ z : ℤ, V ((turn b).go x z) ↔ V x := by
    intro z
    induction z using Int.induction_on with
    | hz => rw [(turn b).zero]
    | hp n ih => rw [←(turn b).add,w];exact ih
    | hn n ih =>
      rw [←w ((turn b).go x _),(turn b).add,sub_add_cancel]
      exact ih
  simpa only [reaches] using a (y.val-x.val)

theorem fixed_iff (h : ∀ i, 0 < B i) :
    act B 1 g = g ↔ ∃ G, liftIndex B G = g := by
  constructor
  · induction g using Quotient.inductionOn with | h D =>
    intro e
    obtain ⟨k,a⟩ := late.mp (show germ (D ∘ move B 1) = germ D from e)
    let P := fun i => D ⟨i,first h i⟩
    refine ⟨germ P,late.mpr ⟨k,fun i l t => ?_⟩⟩
    exact around (fun v => D ⟨i,v⟩) (a i l) t (first h i)
  rintro ⟨G,rfl⟩
  exact still _ _

end Return.Circles.Algebra

/- Start with the cells of a single partition. Each observer
   sees one cell and every one of its translates. Generate a
   Boolean algebra by finite operations in the quotient. -/
open Set Function
namespace Return.Circles.Algebra
open Track Rates Ordering Inspection
variable {i j k n r : ℕ} {d t z : ℤ} {U F : Set ℕ}
variable {B R0 : Budget} {M N : Script} {P Q : Fact} {L : Menu}
variable {X Y : Type} {A C E H : X → Prop}
variable {D E0 : Place B → Prop} {g : Germ (Place B)} {G H0 : Germ ℕ}

def cell (B : Budget) (M : Script) (j : ℕ) : Place B → Prop :=
  fun x => j = M x.1 x.2.val

inductive Generated (B : Budget) (M : Script) (U : Set ℕ) : Germ (Place B) → Prop where
  | base (b : Prop) : Generated B M U (germ (fun _ => b))
  | reads (j : ℕ) (h : j ∈ U) (d : ℤ) : Generated B M U (act B d (germ (cell B M j)))
  | neg {g} : Generated B M U g → Generated B M U (complement g)
  | both {g l} : Generated B M U g → Generated B M U l → Generated B M U (meet g l)

theorem boolean_stock (B : Budget) (M : Script) (U : Set ℕ) :
    Closed (fun A => Generated B M U (germ A)) :=
  ⟨Generated.base,fun _ h => Generated.neg h,fun _ _ h v => Generated.both h v⟩

def site (h : ∀ i, 0 < B i) (i : ℕ) (t : ℤ) : Place B :=
  ⟨i,(turn (B i)).go (first h i) t⟩

theorem site_cell (h : ∀ i, 0 < B i) (a : respects B M) :
    cell B M j (move B d (site h i t)) ↔ j = M i (t+d) := by
  change j = label B M i ((turn (B i)).go ((turn (B i)).go (first h i) t) d) ↔ _
  rw [(turn _).add,read_at a]
  simp only [first,zero_add]

def describes (h : ∀ i, 0 < B i) (M : Script) (U : Set ℕ) (g : Germ (Place B)) :=
  ∃ D : Place B → Prop, germ D = g ∧
    ∃ (F : Set ℕ) (r : ℕ), F.Finite ∧ F ⊆ U ∧
    ∀ i j t u, reading M F r i t = reading M F r j u → (D (site h i t) ↔ D (site h j u))

theorem generated (h : ∀ i, 0 < B i) (a : respects B M) (p : Generated B M U g) :
    describes h M U g := by
  induction p with
  | base b => exact ⟨fun _ => b,rfl,∅,0,finite_empty,empty_subset _,fun _ _ _ _ _ => Iff.rfl⟩
  | reads j l d =>
    refine ⟨cell B M j ∘ move B d,rfl,{j},d.natAbs,finite_singleton _,singleton_subset_iff.mpr l,?_⟩
    intro i k t u e
    simp only [comp_apply,site_cell h a]
    exact Iff.of_eq (congrFun e ⟨(d,j),⟨by omega,by omega⟩,rfl⟩)
  | neg _ ih =>
    obtain ⟨D,rfl,F,r,f,l,w⟩ := ih
    exact ⟨fun x => ¬D x,rfl,F,r,f,l,fun _ _ _ _ e => not_congr (w _ _ _ _ e)⟩
  | both _ _ ih iy =>
    obtain ⟨D,rfl,F,r,f,l,w⟩ := ih
    obtain ⟨E,rfl,H,m,y,z,q⟩ := iy
    exact ⟨fun x => D x ∧ E x,rfl,F ∪ H,max r m,f.union y,union_subset l z,
      fun _ _ _ _ e => and_congr
        (w _ _ _ _ (less_reading e (subset_union_left ..) (le_max_left ..)))
        (q _ _ _ _ (less_reading e (subset_union_right ..) (le_max_right ..)))⟩

theorem index_visible (h : ∀ i, 0 < B i) (a : respects B M)
    (p : Generated B M U (liftIndex B (germ Q))) : visible M U Q := by
  obtain ⟨D,e,F,r,f,l,w⟩ := generated h a p
  obtain ⟨k,c⟩ := late.mp (show germ D = germ (raised B Q) from e)
  refine ⟨F,r,k,f,l,fun i u j v t z y => ?_⟩
  exact (c i u (site h i t).2).symm.trans ((w i j t z y).trans (c j v (site h j z).2))

end Return.Circles.Algebra

/- The local criterion gives the exact intersection with the
   fixed algebra. No closure under limits or countable joins. -/
open Set Function
namespace Return.Circles.Algebra
open Track Rates Ordering Inspection
variable {i j k n r : ℕ} {d t z : ℤ} {U F : Set ℕ}
variable {B R0 : Budget} {M N : Script} {P Q : Fact} {L : Menu}
variable {X Y : Type} {A C E H : X → Prop}
variable {D E0 : Place B → Prop} {g : Germ (Place B)} {G H0 : Germ ℕ}

def report (M : Script) (F : Set ℕ) (r : ℕ) (x : Place B) : Picture F r :=
  reading M F r x.1 x.2.val

theorem one_entry (a : respects B M) (l : F ⊆ U) (v : window F r) :
    Generated B M U (germ (fun x => report M F r x v)) := by
  have e : (fun x : Place B => report M F r x v) = cell B M v.val.2 ∘ move B v.val.1 := by
    funext x
    change (v.val.2 = M x.1 (x.2.val+v.val.1)) =
      (v.val.2 = label B M x.1 ((turn _).go x.2 v.val.1))
    rw [read_at a]
  rw [e]
  exact .reads _ (l v.property.2) _

theorem one_outcome (a : respects B M) (f : F.Finite) (l : F ⊆ U) (w : Picture F r) :
    Generated B M U (germ (fun x => report M F r x = w)) := by
  classical
  letI : Finite (window F r) := (finite_window f r).to_subtype
  have b := boolean_stock B M U
  let T := fun A => Generated B M U (germ A)
  have y : ∀ v : window F r, T (fun x => report M F r x v ↔ w v) := by
    intro v
    by_cases h : w v
    · simpa only [h,iff_true] using one_entry a l v
    simpa only [h,iff_false] using b.neg _ (one_entry a l v)
  have p := b.neg _ (Modal.gathers b _ (fun v => b.neg _ (y v)))
  simpa only [not_exists,not_not,funext_iff,eq_iff_iff] using p

theorem test_in (a : respects B M) (f : F.Finite) (l : F ⊆ U) (V : Picture F r → Prop) :
    Generated B M U (germ (fun x => V (report M F r x))) := by
  letI : Finite (window F r) := (finite_window f r).to_subtype
  have b := boolean_stock B M U
  have t := Modal.gathers b
    (fun (w : Picture F r) x => report M F r x = w ∧ V w)
    (fun w => b.meet _ _ (one_outcome a f l w) (b.const _))
  simpa using t

theorem visible_index (a : respects B M) (p : visible M U Q) :
    Generated B M U (liftIndex B (germ Q)) := by
  obtain ⟨F,r,k,V,f,l,w⟩ := table_iff.mpr p
  have e : germ (raised B Q) = germ (fun x => V (report M F r x)) :=
    late.mpr ⟨k,fun i h t => (w i h t.val).symm⟩
  change Generated B M U (germ (raised B Q))
  rw [e]
  exact test_in a f l V

theorem lifts_iff (h : ∀ i, 0 < B i) (a : respects B M) :
    Generated B M U (liftIndex B (germ Q)) ↔ visible M U Q :=
  ⟨index_visible h a,visible_index a⟩

theorem intersection (h : ∀ i, 0 < B i) (a : respects B M) :
    Generated B M U g ∧ act B 1 g = g ↔
      ∃ Q, visible M U Q ∧ liftIndex B (germ Q) = g := by
  constructor
  · rintro ⟨p,e⟩
    obtain ⟨q,rfl⟩ := (fixed_iff h).mp e
    induction q using Quotient.inductionOn with
    | h Q => exact ⟨Q,index_visible h a p,rfl⟩
  rintro ⟨Q,p,rfl⟩
  exact ⟨visible_index a p,still _ _⟩

end Return.Circles.Algebra

/- Index algebras in P(N)/Fin. Countability in the quotient
   and countability upstairs agree. -/
open Set Function
namespace Return.Circles.Algebra
open Track Rates Ordering Inspection
variable {i j k n r : ℕ} {d t z : ℤ} {U F : Set ℕ}
variable {B R0 : Budget} {M N : Script} {P Q : Fact} {L : Menu}
variable {X Y : Type} {A C E H : X → Prop}
variable {D E0 : Place B → Prop} {g : Germ (Place B)} {G H0 : Germ ℕ}

abbrev Diagram := Set ℕ → Set (Germ ℕ)

structure Allowed (A : Diagram) : Prop where
  constants : ∀ U (p : Prop), germ (fun _ => p) ∈ A U
  neg : ∀ U, ∀ g ∈ A U, complement g ∈ A U
  both : ∀ U, ∀ g ∈ A U, ∀ h ∈ A U, meet g h ∈ A U
  small : ∀ U, (A U).Countable
  empty : ∀ g ∈ A ∅, ∃ p : Prop, germ (fun _ => p) = g
  more : ∀ {U V}, U ⊆ V → A U ⊆ A V
  finite : ∀ U, ∀ g ∈ A U, ∃ F : Set ℕ, F.Finite ∧ F ⊆ U ∧ g ∈ A F

def pull (A : Diagram) : Menu := fun U Q => germ Q ∈ A U
def imageOf (L : Menu) : Diagram := fun U => germ '' {Q | L U Q}
variable {J : Diagram}

theorem small_fibre (g : Germ ℕ) : {Q | germ Q = g}.Countable := by
  classical
  induction g using Quotient.inductionOn with
  | h P =>
    let f := fun (s : Finset ℕ) (i : ℕ) => if i ∈ s then ¬ P i else P i
    apply (countable_range f).mono
    intro Q q
    have d : (diff Q P).Finite := same_class.mp q
    refine ⟨d.toFinset,funext fun i => propext ?_⟩
    simp only [f,Finite.mem_toFinset,diff,mem_setOf_eq]
    by_cases b : Q i <;> by_cases c : P i <;> simp [b,c]

theorem countable_pull (a : Allowed J) (U : Set ℕ) : {P | pull J U P}.Countable := by
  have b : (⋃ g ∈ J U, {Q | germ Q = g}).Countable :=
    (a.small U).biUnion (fun g _ => small_fibre g)
  apply b.mono
  intro P h
  rw [mem_iUnion₂]
  exact ⟨germ P,h,rfl⟩

theorem pull_rules (a : Allowed J) : Rules (pull J) := by
  constructor
  · intro U
    exact ⟨a.constants U,fun _ p => a.neg U _ p,fun _ _ g p => a.both U _ g _ p⟩
  · exact countable_pull a
  · rintro U P ⟨k,q,b⟩
    have e : germ P = germ (fun _ => q) := late_index.mpr ⟨k,b⟩
    unfold pull;rw [e];exact a.constants _ _
  · intro P p
    obtain ⟨q,y⟩ := a.empty _ p
    obtain ⟨k,b⟩ := late_index.mp y.symm
    exact ⟨k,q,b⟩
  · exact fun l _ p => a.more l p
  exact fun U P p => a.finite U _ p

theorem allowed_image (h : Rules L) : Allowed (imageOf L) := by
  constructor
  · exact fun U p => ⟨_,(h.bool U).const p,rfl⟩
  · rintro U _ ⟨P,p,rfl⟩
    exact ⟨_,(h.bool U).neg _ p,rfl⟩
  · rintro U _ ⟨P,p,rfl⟩ _ ⟨Q,q,rfl⟩
    exact ⟨_,(h.bool U).meet _ _ p q,rfl⟩
  · exact fun U => (h.count U).image _
  · rintro _ ⟨P,p,rfl⟩
    obtain ⟨k,b,g⟩ := h.empty _ p
    exact ⟨b,(late_index.mpr ⟨k,g⟩).symm⟩
  · exact fun l _ ⟨P,p,e⟩ => ⟨P,h.more l _ p,e⟩
  rintro U _ ⟨P,p,rfl⟩
  obtain ⟨F,f,l,b⟩ := h.finite _ _ p
  exact ⟨F,f,l,P,b,rfl⟩

theorem up_down (h : Rules L) : pull (imageOf L) = L := by
  funext U P
  refine propext ⟨?_,fun p => ⟨P,p,rfl⟩⟩
  rintro ⟨Q,q,e⟩
  obtain ⟨k,b⟩ := late_index.mp e
  exact adjust h q b

theorem down_up (J : Diagram) : imageOf (pull J) = J := by
  funext U
  apply Set.ext
  intro g
  induction g using Quotient.inductionOn with
  | h P =>
    exact ⟨fun ⟨Q,q,e⟩ => e ▸ (show germ Q ∈ J U from q),fun p => ⟨P,p,rfl⟩⟩

end Return.Circles.Algebra

/- Relative fixed algebras. Prescribe countably generated algebras
   on the actual set of indices, simultaneously, for every group.
   We can prescribe a common local distribution as well. -/
open Set Function
namespace Return.Circles.Algebra
open Track Rates Ordering Inspection
variable {i j k n r : ℕ} {d t z : ℤ} {U F : Set ℕ}
variable {B R0 : Budget} {M N : Script} {P Q : Fact} {L : Menu}
variable {X Y : Type} {A C E H : X → Prop}
variable {D E0 : Place B → Prop} {g : Germ (Place B)} {G H0 : Germ ℕ}
variable {J : Diagram}

def relative (B : Budget) (M : Script) : Diagram :=
  fun U => {G | Generated B M U (liftIndex B G)}

theorem relative_eq (h : ∀ i, 0 < B i) (a : respects B M) :
    relative B M = imageOf (visible M) := by
  rw [←down_up (relative B M)]
  exact congrArg imageOf (show pull (relative B M) = visible M from
    funext fun U => funext fun Q => propext (lifts_iff h a (U:=U) (Q:=Q)))

theorem subalgebra (h : ∀ i, 0 < B i) :
    {g | Generated B M U g ∧ act B 1 g = g} = liftIndex B '' relative B M U := by
  ext g
  constructor
  · rintro ⟨p,e⟩
    obtain ⟨q,rfl⟩ := (fixed_iff h).mp e
    exact ⟨q,p,rfl⟩
  rintro ⟨q,v,rfl⟩
  exact ⟨v,still _ _⟩

theorem necessary_rules (h : ∀ i, 0 < B i) (a : respects B M) : Allowed (relative B M) := by
  rw [relative_eq h a]
  exact allowed_image (necessary M)

theorem relative_iff (h : ∀ i, 0 < B i) (a : respects B M) :
    relative B M = J ↔ visible M = pull J := by
  rw [relative_eq h a]
  constructor
  · intro e
    rw [←e,up_down (necessary M)]
  intro e
  rw [e,down_up]

def realises (B R0 : Budget) :=
  ∃ M, respects B M ∧ primitive B M ∧ frequent M ∧
    ∀ J, Allowed J → ∃ N, respects B N ∧ primitive B N ∧ frequent N ∧
      same_decks B R0 M N ∧ relative B N = J

theorem as_menus (h : ∀ i, 0 < B i) : realises B R0 ↔ full_range B R0 := by
  constructor
  · rintro ⟨M,p,d,f,y⟩
    refine ⟨M,p,d,f,fun L u => ?_⟩
    obtain ⟨N,l,q,m,k,v⟩ := y _ (allowed_image u)
    exact ⟨N,l,q,m,k,((relative_iff h l).mp v).trans (up_down u)⟩
  rintro ⟨M,p,d,f,y⟩
  refine ⟨M,p,d,f,fun J u => ?_⟩
  obtain ⟨N,l,q,m,k,v⟩ := y _ (pull_rules u)
  exact ⟨N,l,q,m,k,(relative_iff h l).mpr v⟩

theorem main_result (h : ∀ i, 0 < B i) :
    realises B R0 ↔ grows B ∧ ∃ a, ∀ i, R0 i ≤ a :=
  (as_menus h).trans (decks_iff h)

theorem from_one_list (h : ∀ i, 0 < B i) :
    realises B R0 ↔ from_library B R0 :=
  (as_menus h).trans (library_iff h).symm

end Return.Circles.Algebra

#print axioms Return.Circles.Algebra.same_class
#print axioms Return.Circles.Algebra.late
#print axioms Return.Circles.Algebra.late_index
#print axioms Return.Circles.Algebra.composition
#print axioms Return.Circles.Algebra.faithful
#print axioms Return.Circles.Algebra.still
#print axioms Return.Circles.Algebra.around
#print axioms Return.Circles.Algebra.fixed_iff
#print axioms Return.Circles.Algebra.boolean_stock
#print axioms Return.Circles.Algebra.site_cell
#print axioms Return.Circles.Algebra.generated
#print axioms Return.Circles.Algebra.index_visible
#print axioms Return.Circles.Algebra.one_entry
#print axioms Return.Circles.Algebra.one_outcome
#print axioms Return.Circles.Algebra.test_in
#print axioms Return.Circles.Algebra.visible_index
#print axioms Return.Circles.Algebra.lifts_iff
#print axioms Return.Circles.Algebra.intersection
#print axioms Return.Circles.Algebra.small_fibre
#print axioms Return.Circles.Algebra.countable_pull
#print axioms Return.Circles.Algebra.pull_rules
#print axioms Return.Circles.Algebra.allowed_image
#print axioms Return.Circles.Algebra.up_down
#print axioms Return.Circles.Algebra.down_up
#print axioms Return.Circles.Algebra.relative_eq
#print axioms Return.Circles.Algebra.subalgebra
#print axioms Return.Circles.Algebra.necessary_rules
#print axioms Return.Circles.Algebra.relative_iff
#print axioms Return.Circles.Algebra.as_menus
#print axioms Return.Circles.Algebra.main_result
#print axioms Return.Circles.Algebra.from_one_list
