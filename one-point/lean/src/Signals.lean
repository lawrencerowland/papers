import Bricks

/-! Construction of two signals per level.
    Any choice of one signal per level admits common aligned prefix
    returns with a bound uniform in the finite list of choices.
    Within a pair no displacement gives syndetic simultaneous ones.
-/
namespace Blue

abbrev PairSeq := ℕ → Bool → Word

def Same (Z : PairSeq) (s : Word) (n l t : ℕ) :=
  ∀ i < n, ∀ j < l, Z i (s i) (t+j) = Z i (s i) j

def Aligned (Z : PairSeq) (n : ℕ) :=
  ∀ l d, 0 < d → ∃ h, ∀ (s : Word) (a : ℕ),
    ∃ t, a ≤ t ∧ t ≤ a+h ∧ d ∣ t ∧ Same Z s n l t

def Apart (x y : Word) :=
  ∀ m : ℕ, ¬Often (fun r => x r = true ∧ y (r+m) = true)

structure Guards (Z : PairSeq) : Prop where
  starts : ∀ i c, Z i c 0 = true
  good : ∀ n, Aligned Z n
  bad : ∀ i, Apart (Z i false) (Z i true)

namespace Signal
variable {x y z : Block} {F G : Bool → Block} {a b c g i j k l r u m n : ℕ}

/-- A run placed at any absolute offset lets us find the start of an
aligned stack of g+1 copies. -/
def Run (x y : Block) (g : ℕ) :=
  ∀ o : ℕ, ∃ a, At (stack x 0 g) y a ∧ x.n ∣ o+a

theorem Run.lift (h : Run x y g) (w : At y z a) : Run x z g := by
  intro o
  obtain ⟨r,t,e⟩ := h (o+a)
  exact ⟨a+r,t.thenAt w,by rwa [← Nat.add_assoc]⟩

theorem Run.opposite (h : Run x y g) : Run (neg x) (neg y) g := by
  intro o
  obtain ⟨r,t,e⟩ := h o
  have l : (stack (neg x) 0 g).n = (stack x 0 g).n := by simp [stack_n,neg]
  refine ⟨r,⟨by rw [l]; exact t.fits,fun i p => ?_⟩,e⟩
  have p' := l ▸ p
  rw [repeated p]
  change (!(y.val (r+i))) = (!(x.val (i % x.n)))
  rw [t.read i p',repeated p']

def stairs (x : Block) (g : ℕ) := stack (stack x 0 g) 1 x.n

theorem stairs_run (x : Block) (g : ℕ) : Run x (stairs x g) g := by
  intro o
  have p := Nat.mod_lt o x.pos
  let j := x.n - o % x.n
  refine ⟨_,stacked (stack x 0 g) 1 (show j ≤ x.n by dsimp only [j]; omega),?_⟩
  rw [Nat.mul_add,Nat.mul_one,←Nat.add_assoc,Nat.add_right_comm]
  apply Nat.dvd_add
  · refine ⟨o / x.n + 1,?_⟩
    have := Nat.mod_add_div o x.n
    rw [Nat.mul_add,Nat.mul_one]
    dsimp only [j]
    omega
  · refine Nat.dvd_trans ?_ (Nat.dvd_mul_left _ j)
    rw [stack_n,Nat.add_zero]
    exact Nat.dvd_add (Nat.dvd_mul_left _ _) dvd_rfl

def Rich (F : Bool → Block) (y : Block) (g : ℕ) :=
  ∀ b, Run (F b) y g ∧ Run (neg (F b)) y g

theorem Rich.opposite (h : Rich F y g) : Rich F (neg y) g := by
  intro b
  have p := (h b).2.opposite
  rw [inv] at p
  exact ⟨p,(h b).1.opposite⟩

theorem Rich.lift (h : Rich F y g) (w : At y z a) : Rich F z g :=
  fun b => ⟨(h b).1.lift w,(h b).2.lift w⟩

theorem Built.stairs_built (p : Built F x) (g : ℕ) : Built F (stairs x g) :=
  (p.stack_built (Nat.zero_le _) _).stack_built le_rfl _

theorem common (F : Bool → Block) (g : ℕ) :
    ∃ y, Built F y ∧ Rich F y g := by
  let f := fun b => join (stairs (F b) g) 0 (stairs (neg (F b)) g)
  have u : ∀ b, Built F (f b) := fun b =>
    .add 0 (by decide) ((Built.root b).stairs_built g) ((Built.turn (.root b)).stairs_built g)
  have a : ∀ b, Run (F b) (f b) g ∧ Run (neg (F b)) (f b) g :=
    fun _ => ⟨(stairs_run _ g).lift (front _ _ _),(stairs_run _ g).lift (back _ _ _)⟩
  refine ⟨join (f false) 0 (f true),.add _ (by decide) (u _) (u _),?_⟩
  intro b
  have w : ∃ a, At (f b) (join (f false) 0 (f true)) a := by
    cases b
    · exact ⟨_,front _ _ _⟩
    · exact ⟨_,back _ _ _⟩
  obtain ⟨_,d⟩ := w
  exact ⟨(a b).1.lift d,(a b).2.lift d⟩

/-- Equal lengths, with a long opposite section at displacement m. -/
def Opposes (x y : Block) (m k : ℕ) := ∃ a,
  a+k ≤ x.n ∧ a+m+k ≤ y.n ∧ ∀ j < k, y.val (a+m+j) = !(x.val (a+j))

theorem shifted_pair (h : Built F x) (m k : ℕ) :
    ∃ u v, Built F u ∧ Built F v ∧ u.n = v.n ∧ Opposes u v m k := by
  let c := stack x 0 m
  let d := stack x 1 m
  let w := stack x 0 k
  let u := join (join c 0 w) 0 d
  let v := join (join d 0 (neg w)) 0 c
  have pc : Built F c := h.stack_built (by decide) _
  have pd : Built F d := h.stack_built le_rfl _
  have pw : Built F w := h.stack_built (by decide) _
  have e : d.n = c.n + m := by
    simp only [c,d,stack_n,Nat.mul_add,Nat.mul_one,Nat.add_zero]
    omega
  have l : k ≤ w.n := by
    have t := Nat.le_mul_of_pos_right k x.pos
    simp only [w,stack_n,Nat.add_zero]
    omega
  refine ⟨u,v,.add _ (by decide) (.add _ (by decide) pc pw) pd,
    .add _ (by decide) (.add _ (by decide) pd (.turn pw)) pc,?_,c.n,?_,?_,?_⟩
  · simp only [u,v,join,neg]; omega
  · simp only [u,join]; omega
  · simp only [v,join,neg]; omega
  · have f : At w u c.n := by
      simpa only [Nat.add_zero,Nat.zero_add] using
        (back c 0 w).thenAt (front (join c 0 w) 0 d)
    have q : At (neg w) v (c.n+m) := by
      rw [← e]
      simpa only [Nat.add_zero,Nat.zero_add] using
        (back d 0 (neg w)).thenAt (front (join d 0 (neg w)) 0 c)
    intro j t
    rw [q.read _ (t.trans_le l),f.read _ (t.trans_le l)]
    rfl

theorem round_step (F : Bool → Block) (eq : (F true).n = (F false).n) (g m k : ℕ) :
    ∃ G : Bool → Block, (G true).n = (G false).n ∧
      (∀ b, Built F (G b) ∧ At (F b) (G b) 0 ∧ (F b).n < (G b).n ∧ Rich F (G b) g) ∧
      Opposes (G false) (G true) m k := by
  obtain ⟨w,p,wg⟩ := common F g
  obtain ⟨u,v,x,y,e,r,_t,z,q⟩ := shifted_pair p m k
  let P := fun b => join (F b) 0 w
  let G := fun b : Bool => join (P b) 0 (if b then v else u)
  have f : (P true).n = (P false).n := by simp [P,join,eq]
  refine ⟨G,?_,?_,(P false).n + r,?_,?_,?_⟩
  · simp [G,join,e,f]
  · intro b
    have l : Built F (if b then v else u) := by split <;> assumption
    have a : At (P b) (G b) 0 := front _ _ _
    refine ⟨.add _ (by decide) (.add _ (by decide) (.root b) p) l,
      (front (F b) 0 w).thenAt a,?_,(wg.lift (back _ _ _)).lift a⟩
    have := w.pos
    simp only [P,G,join]
    omega
  · change _ ≤ (P false).n + 0 + u.n
    omega
  · change _ ≤ (P true).n + 0 + v.n
    omega
  · have a : At u (G false) (P false).n := back _ _ _
    have b : At v (G true) (P false).n := by rw [←f]; exact back _ _ _
    intro j l
    rw [Nat.add_assoc (P false).n,Nat.add_assoc (P false).n,
      Nat.add_assoc (P false).n,b.read _ (by omega),a.read _ (by omega)]
    exact q j l

end Signal
end Blue

#print axioms Blue.Signal.Run.lift
#print axioms Blue.Signal.Run.opposite
#print axioms Blue.Signal.stairs_run
#print axioms Blue.Signal.Rich.opposite
#print axioms Blue.Signal.Rich.lift
#print axioms Blue.Signal.Built.stairs_built
#print axioms Blue.Signal.common
#print axioms Blue.Signal.shifted_pair
#print axioms Blue.Signal.round_step
