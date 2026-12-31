import Signals

/-! Infinite limits for the signal construction. -/
namespace Blue

theorem chain {α : Type} (a : α) (P : ℕ → α → α → Prop)
    (w : ∀ i x, ∃ y, P i x y) :
    ∃ f : ℕ → α, f 0 = a ∧ ∀ i, P i (f i) (f (i+1)) := by
  classical
  choose g h using w
  exact ⟨Nat.rec a g,rfl,fun i => h i _⟩

namespace Signal
variable {Z : PairSeq} {F G : Bool → Block} {x y z : Block} {a b d i j k l r u m n : ℕ}

def Suits (Z : PairSeq) (n d : ℕ) (x y : Block) :=
  ∀ (s : Word) (o : ℕ), ∃ a, At x y a ∧ d ∣ o+a ∧ Same Z s n x.n (o+a)

theorem suit (g : ℕ) (r : Run x y g)
    (p : ∀ (s : Word) (a : ℕ), ∃ t, a ≤ t ∧ t ≤ a+g ∧ (d*x.n) ∣ t ∧ Same Z s n x.n t) :
    Suits Z n d x y := by
  intro s o
  obtain ⟨b,v,h⟩ := r o
  obtain ⟨t,e,l,w,q⟩ := p s (o+b)
  have t' := Nat.dvd_trans (Nat.dvd_mul_left x.n d) w
  have j := Nat.dvd_sub e t' h
  let m := t-(o+b)
  have l' : m ≤ g := by dsimp only [m]; omega
  have atM : At x (stack x 0 g) m := by
    have a := Nat.div_le_self m x.n
    have e' := stack_read x (show m/x.n < g+1 by omega)
    rwa [Nat.div_mul_cancel j] at e'
  have ar : o+(b+m) = t := by dsimp only [m]; omega
  exact ⟨b+m,atM.thenAt v,ar.symm ▸ Nat.dvd_trans (Nat.dvd_mul_right d x.n) w,
    ar.symm ▸ q⟩

abbrev Pair := {F : Bool → Block // (F true).n = (F false).n}
def width (F : Pair) := (F.val false).n
theorem same_size (F : Pair) (b : Bool) : (F.val b).n = width F := by
  cases b
  · rfl
  · exact F.property

def initial : Pair := ⟨fun _ => ⟨1,fun _ => true,by decide⟩,rfl⟩

/-- We revisit every modulus and every displacement at unboundedly many rounds. -/
def index (b : ℕ) := (Nat.unpair b).1

structure Step (Z : PairSeq) (n b : ℕ) (F G : Pair) : Prop where
  built : ∀ c, Built F.val (G.val c)
  first : ∀ c, At (F.val c) (G.val c) 0
  grows : width F < width G
  suits : ∀ c e, Suits Z n (index b + 1) (F.val e) (G.val c) ∧
    Suits Z n (index b + 1) (F.val e) (neg (G.val c))
  opposite : Opposes (G.val false) (G.val true) (index b) b

theorem step_exists (p : Aligned Z n) (b : ℕ) (F : Pair) :
    ∃ G, Step Z n b F G := by
  have w : 0 < width F := (F.val false).pos
  obtain ⟨g,t⟩ := p (width F) ((index b + 1)*width F) (Nat.mul_pos (by omega) w)
  obtain ⟨H,e,u,v⟩ := round_step F.val F.property g (index b) b
  refine ⟨⟨H,e⟩,fun c => (u c).1, fun c => (u c).2.1, (u false).2.2.1,?_,v⟩
  intro c a
  have o := (u c).2.2.2
  exact ⟨suit _ (o a).1 (by rw [same_size]; exact t),
    suit _ (o.opposite a).1 (by rw [same_size]; exact t)⟩

structure Path (Z : PairSeq) (n : ℕ) where
  f : ℕ → Pair
  start : f 0 = initial
  step : ∀ i, Step Z n i (f i) (f (i+1))

namespace Path
variable (P : Path Z n)

def w (P : Path Z n) (c : Bool) (i : ℕ) : Bool := ((P.f i).val c).val i

theorem grows (i : ℕ) : i < width (P.f i) := by
  induction i with
  | zero => rw [P.start]; exact Nat.zero_lt_one
  | succ i ih => exact Nat.succ_lt_succ ih |>.trans_le (P.step i).grows

theorem nested (p : i ≤ j) (c : Bool) : At ((P.f i).val c) ((P.f j).val c) 0 := by
  induction j,p using Nat.le_induction with
  | base => exact At.self _
  | succ j _ ih => exact ih.thenAt ((P.step j).first c)

theorem stable (c : Bool) (p : i < ((P.f j).val c).n) :
    P.w c i = ((P.f j).val c).val i := by
  unfold w
  rcases le_total i j with h|h
  · have a : i < ((P.f i).val c).n := (same_size _ c).symm ▸ P.grows i
    simpa using ((P.nested h c).read i a).symm
  · simpa using (P.nested h c).read i p

theorem origin (c : Bool) : P.w c 0 = true := by
  rw [w,P.start]; rfl

theorem built (h : i ≤ j) (c : Bool) : Built (P.f i).val ((P.f j).val c) := by
  induction j,h using Nat.le_induction generalizing c with
  | base => exact .root _
  | succ j _ ih => exact ((P.step j).built c).down ih

theorem against : Apart (P.w false) (P.w true) := by
  intro m h
  obtain ⟨g,t⟩ := h
  let b := Nat.pair m (g+1)
  have l : g < b := Nat.right_le_pair _ _
  have o := (P.step b).opposite
  rw [show index b = m by simp [b,index]] at o
  obtain ⟨a,p,q,v⟩ := o
  obtain ⟨u,i,j,x,y⟩ := t a
  have e := v (u-a) (by omega)
  rw [show a+m+(u-a) = u+m by omega, show a+(u-a) = u by omega] at e
  rw [P.stable (j:=b+1) false (by omega)] at x
  rw [P.stable (j:=b+1) true (by omega)] at y
  simp [x,y] at e

/-- One sufficiently late successful round works for any extra
signals for which its two subblocks provide the requested copies. -/
theorem jointAt {Z' : PairSeq} {n' b l d : ℕ} (len : l < width (P.f b))
    (su : ∀ c e, Suits Z' n' d ((P.f b).val e) ((P.f (b+1)).val c) ∧
      Suits Z' n' d ((P.f b).val e) (neg ((P.f (b+1)).val c)))
    (s : Word) (a : ℕ) (c : Bool) :
    ∃ t, a ≤ t ∧ t ≤ a+(width (P.f (b+1))+1+width (P.f (b+1))) ∧
      d ∣ t ∧ Same Z' s n' l t ∧ ∀ i < l, P.w c (t+i) = P.w c i := by
  let L := width (P.f (b+1))
  let j := b+1+(a+L)
  have p : a+L ≤ ((P.f j).val c).n := by
    rw [same_size]
    exact le_trans (Nat.le_add_left _ _) (P.grows j).le
  have w := P.built (show b+1 ≤ j by dsimp only [j]; omega) c
  obtain ⟨e,t,w',low,high⟩ := w.near L (same_size _) p
  have q : ∃ v, At ((P.f b).val c) ((P.f j).val c) (t+v) ∧ v ≤ L ∧
      d ∣ t+v ∧ Same Z' s n' ((P.f b).val c).n (t+v) := by
    have z := su e c
    rcases w' with r|r
    · obtain ⟨v,g,o,m⟩ := z.1 s t
      have f := g.fits
      rw [same_size (P.f (b+1))] at f
      exact ⟨_,g.thenAt r,le_trans (Nat.le_add_right _ _) f,o,m⟩
    · obtain ⟨v,g,o,m⟩ := z.2 s t
      have f := g.fits
      change _ ≤ ((P.f (b+1)).val e).n at f
      rw [same_size (P.f (b+1))] at f
      exact ⟨_,g.thenAt r,le_trans (Nat.le_add_right _ _) f,o,m⟩
  obtain ⟨v,g,o,m,e⟩ := q
  rw [←same_size _ c] at len
  refine ⟨t+v,by omega,by omega,m,fun i h r f => e i h r (by omega),?_⟩
  intro i u
  have t' := g.fits
  rw [P.stable (j:=j) c (by omega),g.read i (by omega),P.stable (j:=b) c (by omega)]

theorem joint (l d : ℕ) (pd : 0 < d) :
    ∃ h, ∀ (s : Word) (a : ℕ) (c : Bool),
      ∃ t, a ≤ t ∧ t ≤ a+h ∧ d ∣ t ∧ Same Z s n l t ∧
        ∀ i < l, P.w c (t+i) = P.w c i := by
  let b := Nat.pair (d-1) l
  have ib : index b + 1 = d := by simp [index,b,Nat.sub_add_cancel pd]
  have len : l < width (P.f b) := lt_of_le_of_lt (Nat.right_le_pair _ _) (P.grows b)
  rw [← ib]
  exact ⟨_,P.jointAt len (P.step b).suits⟩

end Path

def Sound (n : ℕ) (Z : PairSeq) : Prop :=
  Aligned Z n ∧ ∀ i < n, (∀ c, Z i c 0 = true) ∧ Apart (Z i false) (Z i true)

theorem extend (p : Sound n Z) : ∃ X, Sound (n+1) X ∧ ∀ i < n, X i = Z i := by
  obtain ⟨f,h,u⟩ := chain initial (fun i => Step Z n i) (step_exists p.1)
  let P : Path Z n := ⟨f,h,u⟩
  let X : PairSeq := fun i => if i = n then P.w else Z i
  have before : ∀ i < n, X i = Z i := by
    intro i l
    simp [X,ne_of_lt l]
  have fresh : X n = P.w := by simp [X]
  refine ⟨X,⟨?_,?_⟩,before⟩
  · intro l d k
    obtain ⟨r,w⟩ := P.joint l d k
    refine ⟨r,fun s a => ?_⟩
    obtain ⟨t,e,v,b,z,q⟩ := w s a (s n)
    refine ⟨t,e,v,b,fun i l' j m => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ l') with g|g
    · rw [before i g]
      exact z i g j m
    · rw [g,fresh]
      exact q j m
  · intro i l
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with g|g
    · rw [before i g]
      exact p.2 i g
    · rw [g,fresh]
      exact ⟨P.origin,P.against⟩

theorem seed : Sound 0 (fun _ _ _ => true) := by
  refine ⟨fun l d hd => ⟨d,fun s a => ?_⟩,by simp⟩
  have lo := Nat.mod_lt a hd
  have eq := Nat.mod_add_div a d
  refine ⟨d * (a/d+1),?_,?_,Nat.dvd_mul_right _ _,fun i h => by omega⟩ <;>
    rw [Nat.mul_add,Nat.mul_one] <;> omega

end Signal

open Signal in
theorem guards_exist : ∃ Z : PairSeq, Guards Z := by
  let seed' : PairSeq := fun _ _ _ => true
  have step : ∀ n (X : PairSeq), ∃ Y, Sound n X →
      Sound (n+1) Y ∧ ∀ i < n, Y i = X i := by
    intro n X
    by_cases h : Sound n X
    · obtain ⟨Y,p⟩ := extend h
      exact ⟨Y,fun _ => p⟩
    · exact ⟨X,fun s => (h s).elim⟩
  obtain ⟨f,e,w⟩ := chain seed' _ step
  have ok : ∀ n, Sound n (f n) := by
    intro n
    induction n with
    | zero => rw [e]; exact seed
    | succ n ih => exact (w n ih).1
  let Z : PairSeq := fun i => f (i+1) i
  have v : ∀ n, ∀ i < n, f n i = Z i := by
    intro n i h
    change i+1 ≤ n at h
    induction n,h using Nat.le_induction with
    | base => rfl
    | succ n l ih => exact ((w n (ok n)).2 i l).trans ih
  refine ⟨Z,fun i => ((ok (i+1)).2 i (Nat.lt_succ_self _)).1,?_,
    fun i => ((ok (i+1)).2 i (Nat.lt_succ_self _)).2⟩
  intro n l d u
  obtain ⟨r,p⟩ := (ok n).1 l d u
  refine ⟨r,fun s a => ?_⟩
  obtain ⟨t,m,b,c,q⟩ := p s a
  refine ⟨t,m,b,c,fun i h j k => ?_⟩
  rw [← v n i h]
  exact q _ h _ k

end Blue

#print axioms Blue.chain
#print axioms Blue.Signal.suit
#print axioms Blue.Signal.same_size
#print axioms Blue.Signal.step_exists
#print axioms Blue.Signal.Path.grows
#print axioms Blue.Signal.Path.nested
#print axioms Blue.Signal.Path.stable
#print axioms Blue.Signal.Path.origin
#print axioms Blue.Signal.Path.built
#print axioms Blue.Signal.Path.against
#print axioms Blue.Signal.Path.jointAt
#print axioms Blue.Signal.Path.joint
#print axioms Blue.Signal.extend
#print axioms Blue.Signal.seed
#print axioms Blue.guards_exist
