import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.PushNeg

/- A finite binary word has a specified length. Values beyond
   that length play no role. Given W of positive length l, put
       V = W^(2l) (W0)^(2l) W.
   The next word is V followed by its bitwise complement.
   Each arm ends with a whole copy, so the one-letter spacers
   never accumulate across levels. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}

abbrev Word := ℕ → Bool

def flip (c e : Bool) := if c then !e else e

theorem combine (c d : Bool) :
    ∃ z, ∀ e, flip c (flip d e) = flip z e := by
  refine ⟨flip c d,?_⟩
  intro e
  cases c <;> cases d <;> cases e <;> rfl

def run (l : ℕ) := 2*l*l
def span (l : ℕ) := run l + 2*l*(l+1) + l
def side (l : ℕ) (c : Bool) := if c then span l else 0

def strip (l : ℕ) (W : Word) (t : ℕ) : Bool :=
  if t < run l then W (t%l)
  else let j := (t-run l)%(l+1)
       if j < l then W j else false

def both (l : ℕ) (W : Word) (t : ℕ) : Bool :=
  if t < span l then strip l W t else !(strip l W (t-span l))

def len : ℕ → ℕ
  | 0 => 1
  | n+1 => 2*span (len n)

def block : ℕ → Word
  | 0 => fun _ => false
  | n+1 => both (len n) (block n)

theorem identity (l : ℕ) : span l = run l + run l + 3*l := by
  unfold span run
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem lengthens (n : ℕ) : n < len n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [len,identity];omega

theorem pos (n : ℕ) : 0 < len n := Nat.zero_lt_of_lt (lengthens n)
theorem grows (n : ℕ) : len n < len (n+1) := by
  have := pos n
  rw [len,identity]
  omega

theorem longer (h : n ≤ m) : len n ≤ len m :=
  (strictMono_nat_of_lt_succ grows).monotone h

theorem on_arm (W : Word) (c : Bool) (h : t < span l) :
    both l W (side l c+t) = flip c (strip l W t) := by
  cases c
  · simp [both,side,flip,h]
  simp [both,side,flip]

theorem plain (W : Word) (c : Bool) (h : r < 2*l) (a : j < l) :
    both l W (side l c+r*l+j) = flip c (W j) := by
  have e := Nat.mul_le_mul_right l (show r+1 ≤ 2*l by omega)
  rw [Nat.add_mul,Nat.one_mul] at e
  have b : r*l+j < run l := by unfold run;omega
  rw [Nat.add_assoc,on_arm W c (by rw [identity];omega),strip,if_pos b,
    Nat.add_comm (r*l),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt a]

def spaced (l r : ℕ) := run l + r*(l+1)

theorem spaced_fits (h : r ≤ 2*l) : spaced l r + l ≤ span l := by
  unfold spaced span
  have := Nat.mul_le_mul_right (l+1) h
  omega

theorem marked (W : Word) (c : Bool) (h : r ≤ 2*l) (a : j < l) :
    both l W (side l c+spaced l r+j) = flip c (W j) := by
  have v := spaced_fits h
  rw [Nat.add_assoc,on_arm W c (by omega)]
  have l0 : ¬spaced l r+j < run l := by
    rw [spaced,Nat.add_assoc]
    exact Nat.not_lt.mpr (Nat.le_add_right ..)
  rw [strip,if_neg l0]
  simp only [spaced,Nat.add_assoc,Nat.add_sub_cancel_left]
  rw [Nat.add_comm (r*(l+1)),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : j < l+1),
    if_pos a]

end ThickTimes

/- Inclusive endpoints simplify the induction. Even the time
   immediately after the final letter belongs to a closed tile
   interval. This ensures there is no unbounded gap at a join. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}

def copy (X : Word) (t : ℕ) (Y : Word) (u h : ℕ) :=
  ∀ j < h, X (t+j) = Y (u+j)

def signed (X : Word) (t n : ℕ) (c : Bool) :=
  ∀ j < len n, X (t+j) = flip c (block n j)

theorem plain_copy (c : Bool) (h : r < 2*len n) :
    signed (block (n+1)) (side (len n) c + r*len n) n c :=
  fun _ a => plain (block n) c h a

theorem spaced_copy (c : Bool) (h : r ≤ 2*len n) :
    signed (block (n+1)) (side (len n) c + spaced (len n) r) n c :=
  fun _ a => marked (block n) c h a

theorem on_side (l : ℕ) (c : Bool) : side l c + span l ≤ 2*span l := by
  cases c <;> simp only [side,Bool.false_eq_true,if_false,if_true] <;> omega

theorem tile_in_side (a : t ≤ span (len n)) (c : Bool) :
    ∃ u, u ≤ t ∧ t ≤ u+len n ∧ u+len n ≤ span (len n) ∧
      signed (block (n+1)) (side (len n) c+u) n c := by
  let l := len n
  have p : 0 < l := pos n
  by_cases h : t < run l
  · let r := t/l
    have e : r < 2*l := (Nat.div_lt_iff_lt_mul p).mpr h
    have j : r*l ≤ t := Nat.div_mul_le_self t l
    have q : t < (r+1)*l := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self r)
    rw [Nat.add_mul,Nat.one_mul] at q
    have b : r*l+l ≤ run l := by
      have := Nat.mul_le_mul_right l (show r+1 ≤ 2*l from e)
      rwa [Nat.add_mul,Nat.one_mul] at this
    refine ⟨r*l,j,q.le,?_,plain_copy c e⟩
    rw [identity]
    change r*l+l ≤ run l + run l + 3*l
    omega
  let r := (t-run l)/(l+1)
  have e : r < 2*l+1 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
    rw [Nat.add_mul,Nat.one_mul]
    change t ≤ run l + 2*l*(l+1)+l at a
    change t-run l < 2*l*(l+1)+(l+1)
    omega
  have j : r*(l+1) ≤ t-run l := Nat.div_mul_le_self _ _
  have q : t-run l < (r+1)*(l+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self r)
  rw [Nat.add_mul,Nat.one_mul] at q
  refine ⟨spaced l r,?_,?_,spaced_fits (Nat.le_of_lt_succ e),spaced_copy c (Nat.le_of_lt_succ e)⟩
  · unfold spaced;omega
  change t ≤ spaced l r+l
  unfold spaced
  omega

theorem tile (h : t ≤ len (n+1)) :
    ∃ u c, u ≤ t ∧ t ≤ u+len n ∧ u+len n ≤ len (n+1) ∧
      signed (block (n+1)) u n c := by
  rw [len] at h
  obtain ⟨c,v,e,p⟩ : ∃ c v, t = side (len n) c + v ∧ v ≤ span (len n) := by
    by_cases y : t < span (len n)
    · exact ⟨false,t,by simp [side],y.le⟩
    exact ⟨true,t-span (len n),by simp only [side,if_true];omega,by omega⟩
  obtain ⟨u,a,b,y,z⟩ := tile_in_side p c
  have := on_side (len n) c
  exact ⟨_,_,by omega,by omega,by rw [len];omega,z⟩

theorem nested (a : n ≤ m) (h : t ≤ len m) :
    ∃ u c, u ≤ t ∧ t ≤ u+len n ∧ u+len n ≤ len m ∧ signed (block m) u n c := by
  induction m, a using Nat.le_induction generalizing t with
  | base =>
    exact ⟨0,false,by omega,by omega,by omega,fun _ _ => by simp [flip]⟩
  | succ m _ ih =>
    obtain ⟨u,c,p,q,v,b⟩ := tile h
    obtain ⟨r,d,l,e,f,g⟩ := ih (show t-u ≤ len m by omega)
    obtain ⟨z,y⟩ := combine c d
    refine ⟨u+r,z,by omega,by omega,by omega,fun j k => ?_⟩
    rw [Nat.add_assoc,b _ (by omega),g j k,y]

end ThickTimes

/- The limit word and its language. The allowed infinite
   sequences are exactly the ones whose finite prefixes occur
   in the limit word. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}

theorem copy_refl (X : Word) (t k : ℕ) : copy X t X t k := fun _ _ => rfl

theorem copy_flip (e : copy X t Y u k) : copy Y u X t k := fun j a => (e j a).symm

theorem inside (e : copy X t Y u k) (a : d+n ≤ k) :
    copy X (t+d) Y (u+d) n := by
  intro j l
  rw [Nat.add_assoc,Nat.add_assoc]
  exact e _ (by omega)

theorem prefix_step (h : t < len n) : block (n+1) t = block n t := by
  have p := pos n
  have a := plain_copy false (show 0 < 2*len n by omega) t h
  simpa [side,flip] using a

theorem extends_block (l : n ≤ m) (h : t < len n) : block m t = block n t := by
  induction m, l using Nat.le_induction with
  | base => rfl
  | succ m l ih => exact (prefix_step (h.trans_le (longer l))).trans ih

def limitWord : Word := fun t => block (t+1) t

theorem agrees (h : t < len n) : limitWord t = block n t := by
  rcases le_total (t+1) n with a|a
  · exact (extends_block a (by have := lengthens (t+1);omega)).symm
  exact extends_block a h

def occurs (X : Word) (t k : ℕ) := ∃ u, copy X t limitWord u k

def admits (X : Word) := ∀ k, occurs X 0 k

def read (X : Word) (t : ℕ) : Word := fun j => X (t+j)

theorem time_zero (X : Word) : read X 0 = X := funext fun _ => by simp [read]

theorem read_twice (X : Word) (t u : ℕ) : read (read X t) u = read X (t+u) :=
  funext fun _ => (congrArg X (Nat.add_assoc _ _ _)).symm

theorem limit_ok : admits limitWord := fun _ => ⟨_,copy_refl _ _ _⟩

theorem advance (h : admits X) (t : ℕ) : admits (read X t) := by
  intro k
  obtain ⟨u,z⟩ := h (t+k)
  exact ⟨u+t,fun i p => by
    simpa only [read,Nat.zero_add,Nat.add_assoc] using z (t+i) (by omega)⟩

theorem occurrence (h : admits X) (k : ℕ) : ∃ n t, t+k ≤ len n ∧ copy X 0 (block n) t k := by
  obtain ⟨u,v⟩ := h k
  refine ⟨u+k,u,(lengthens _).le,fun i p => (v i p).trans (agrees ?_)⟩
  have := lengthens (u+k)
  omega

theorem long_piece (h : admits X) (n t : ℕ) :
    ∃ u c, t ≤ u ∧ u+len n ≤ t+2*len n ∧ signed X u n c := by
  obtain ⟨m,s,l,b⟩ := occurrence h (t+2*len n)
  have v : n ≤ m := by
    by_contra e
    have := longer (show m ≤ n by omega)
    have := pos n
    omega
  obtain ⟨z,c,a,d,_,g⟩ := nested v (show s+t+len n ≤ len m by omega)
  refine ⟨z-s,c,by omega,by omega,fun j y => ?_⟩
  have k := b (z-s+j) (by omega)
  rw [Nat.zero_add,show s+(z-s+j)=z+j by omega] at k
  exact k.trans (g j y)

end ThickTimes

/- In the spaced part of either arm the start advances by
   one residue at each new copy. Every sufficiently long
   piece of an allowed word therefore contains a copy of a
   chosen sign aligned to any prescribed initial position. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}

theorem hit_residue (a : 0 < l) (t : ℕ) :
    ∃ r, r ≤ 2*l ∧ (t+spaced l r)%l = 0 := by
  let v := (t+run l)%l
  have h : v < l := Nat.mod_lt _ a
  refine ⟨l-v,by omega,?_⟩
  rw [spaced,Nat.mul_add,Nat.mul_one,←Nat.add_assoc,Nat.add_comm ((l-v)*l),
    ←Nat.add_assoc,Nat.add_mul_mod_self_right,←Nat.mod_add_mod]
  change (v+(l-v))%l = 0
  rw [Nat.add_sub_of_le h.le,Nat.mod_self]

theorem sign_choice (c e : Bool) : ∃ d, ∀ v, flip c (flip d v) = flip e v := by
  exact ⟨flip c e,by intro v;cases c <;> cases e <;> cases v <;> rfl⟩

def rangeLen (n : ℕ) := 2*len (n+1)

theorem aligned (a : admits X) (n t : ℕ) (e : Bool) :
    ∃ v, v%len n = 0 ∧ v+len n ≤ rangeLen n ∧ signed X (t+v) n e := by
  obtain ⟨u,c,h,p,y⟩ := long_piece a (n+1) t
  obtain ⟨d,b⟩ := sign_choice c e
  let l := len n
  let q := side l d
  obtain ⟨r,f,g⟩ := hit_residue (pos n) (u-t+q)
  let v := (u-t+q)+spaced l r
  have s : q+spaced l r+l ≤ len (n+1) := by
    have m := on_side l d
    have w := spaced_fits f
    rw [len]
    dsimp only [l,q] at *
    omega
  refine ⟨v,g,by unfold rangeLen;dsimp only [v,l] at *;omega,fun j k => ?_⟩
  have m : t+v+j = u+(side l d+spaced l r+j) := by dsimp only [v,q];omega
  rw [m,y _ (by dsimp only [q,l] at *;omega),spaced_copy d f _ k,b]

theorem returns (a : admits X) (b : admits Y) (k : ℕ) :
    ∃ w, ∀ t, ∃ u, t ≤ u ∧ u ≤ t+w ∧ copy X u Y 0 k := by
  obtain ⟨n,v,l,h⟩ := occurrence b k
  refine ⟨rangeLen n,fun t => ?_⟩
  obtain ⟨s,_,e,p⟩ := aligned a n t false
  refine ⟨t+s+v,by omega,by omega,fun j d => ?_⟩
  rw [Nat.add_assoc (t+s),p _ (by omega),h j d]
  rfl

theorem happens (a : admits X) (k : ℕ) :
    ∃ w, ∀ t, ∃ u, t ≤ u ∧ u ≤ t+w ∧ copy limitWord u X 0 k :=
  returns limit_ok a k

end ThickTimes

#print axioms ThickTimes.combine
#print axioms ThickTimes.identity
#print axioms ThickTimes.lengthens
#print axioms ThickTimes.pos
#print axioms ThickTimes.grows
#print axioms ThickTimes.longer
#print axioms ThickTimes.on_arm
#print axioms ThickTimes.plain
#print axioms ThickTimes.spaced_fits
#print axioms ThickTimes.marked
#print axioms ThickTimes.plain_copy
#print axioms ThickTimes.spaced_copy
#print axioms ThickTimes.on_side
#print axioms ThickTimes.tile_in_side
#print axioms ThickTimes.tile
#print axioms ThickTimes.nested
#print axioms ThickTimes.copy_refl
#print axioms ThickTimes.copy_flip
#print axioms ThickTimes.inside
#print axioms ThickTimes.prefix_step
#print axioms ThickTimes.extends_block
#print axioms ThickTimes.agrees
#print axioms ThickTimes.time_zero
#print axioms ThickTimes.read_twice
#print axioms ThickTimes.limit_ok
#print axioms ThickTimes.advance
#print axioms ThickTimes.occurrence
#print axioms ThickTimes.long_piece
#print axioms ThickTimes.hit_residue
#print axioms ThickTimes.sign_choice
#print axioms ThickTimes.aligned
#print axioms ThickTimes.returns
#print axioms ThickTimes.happens
