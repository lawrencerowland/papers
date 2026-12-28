import Words

/- The mask is not the limit word. Stage n repeats the nth
   block sufficiently many times, starting at a fresh boundary.
   Its complement is the proposed set of positive times, with
   coordinate i corresponding to the time i+1. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}

def width (n : ℕ) := rangeLen n * len n

def start : ℕ → ℕ
  | 0 => 0
  | n+1 => start n + width n

theorem room (n : ℕ) : len n ≤ rangeLen n := by
  unfold rangeLen
  have := grows n
  omega

theorem wide (n : ℕ) : rangeLen n ≤ width n := by
  have h := Nat.mul_le_mul_left (rangeLen n) (show 1 ≤ len n from pos n)
  rwa [Nat.mul_one] at h

theorem increases (n : ℕ) : start n < start (n+1) := by
  rw [start]
  have := pos n
  have := room n
  have := wide n
  omega

theorem order : StrictMono start := strictMono_nat_of_lt_succ increases

def stage : ℕ → ℕ
  | 0 => 0
  | i+1 => let n := stage i
           if start (n+1) ≤ i+1 then n+1 else n

theorem placed (t : ℕ) : start (stage t) ≤ t ∧ t < start (stage t+1) := by
  induction t with
  | zero =>
    have h := increases 0
    rw [stage]
    exact ⟨le_rfl,h⟩
  | succ i h =>
    simp only [stage]
    have := increases (stage i+1)
    split <;> omega

def mask : Word := fun i =>
  let n := stage i
  block n ((i-start n)%len n)

def target := {t : ℕ | mask t = false}

theorem in_stage (h : u < width n) :
    mask (start n + u) = block n (u%len n) := by
  obtain ⟨p,q⟩ := placed (start n+u)
  have d : start n+u < start (n+1) := by rw [start];omega
  have g : stage (start n+u) < n+1 := order.lt_iff_lt.mp (p.trans_lt d)
  have l : n < stage (start n+u)+1 := order.lt_iff_lt.mp ((Nat.le_add_right ..).trans_lt q)
  simp only [mask,show stage (start n+u)=n by omega,Nat.add_sub_cancel_left]

theorem full_period (h : j < len n) (v : u%len n = 0) (w : u+len n ≤ width n) :
    mask (start n + u + j) = block n j := by
  rw [Nat.add_assoc,in_stage (by omega),←Nat.mod_add_mod,v,Nat.zero_add,Nat.mod_eq_of_lt h]

theorem first_copy (n : ℕ) (h : j < len n) : mask (start n+j) = block n j := by
  have := room n
  have := wide n
  rw [in_stage (by omega),Nat.mod_eq_of_lt h]

theorem opposite (a : admits X) (n : ℕ) :
    ∃ v, v+len n ≤ width n ∧
      ∀ j < len n, mask (start n+v+j) = !(X (start n+v+j)) := by
  obtain ⟨v,g,p,y⟩ := aligned a n (start n) true
  refine ⟨v,p.trans (wide _),fun j l => ?_⟩
  rw [full_period l g (p.trans (wide _)),y j l]
  simp [flip]

end ThickTimes

/- Every sufficiently late window of a fixed size occurs
   in the limit word. A window that crosses a stage boundary
   uses the fact that the next block begins with this one. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}

theorem first_periods (a : t < run (len n)) :
    limitWord t = block n (t%len n) := by
  have w : t < len (n+1) := by rw [len,identity];omega
  rw [agrees w,block,both,if_pos (by rw [identity];omega),strip,if_pos a]

theorem wraps (p : t < start (n+1)) (h : start n ≤ t) (q : j < len n) :
    mask (t+j) = block n (((t-start n)%len n+j)%len n) := by
  rw [Nat.mod_add_mod]
  by_cases b : t+j < start (n+1)
  · rw [start] at b
    conv => lhs;rw [show t+j=start n+(t-start n+j) by omega]
    exact in_stage (by omega)
  let u := t+j-start (n+1)
  have v : u < len n := by dsimp [u];omega
  have e : t-start n+j = u + width n := by
    dsimp only [u]
    rw [start] at b ⊢
    omega
  have l : t+j = start (n+1)+u := by dsimp [u];omega
  rw [l,first_copy _ (v.trans (grows _)),prefix_step v,e,width,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt v]

theorem eventually_in_language (k : ℕ) :
    ∃ b, ∀ t ≥ b, occurs mask t k := by
  refine ⟨start k,fun t a => ?_⟩
  obtain ⟨g,h⟩ := placed t
  have l : k < stage t+1 := order.lt_iff_lt.mp (a.trans_lt h)
  let n := stage t
  have d : k < len n := (lengthens k).trans_le (longer (Nat.le_of_lt_succ l))
  let s := (t-start n)%len n
  have z : s < len n := Nat.mod_lt _ (pos n)
  have q : 2*len n ≤ run (len n) :=
    by simpa only [run,Nat.mul_one] using Nat.mul_le_mul_left (2*len n) (show 1 ≤ len n from pos _)
  refine ⟨s,fun j y => ?_⟩
  rw [first_periods (n:=n) (by omega : s+j < run (len n))]
  exact wraps h g (y.trans d)

end ThickTimes

/- Times are positive, stored with a zero origin. Thus X i
   denotes the indicator at the time i+1. In contrast t is a
   displacement, so the translated coordinate is t+i. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}

def Syndetic (S : Set ℕ) :=
  ∃ h : ℕ, ∀ n, ∃ u, n ≤ u ∧ u < n+h ∧ u ∈ S

def Thick (H : Set ℕ) :=
  ∀ k : ℕ, ∃ t, ∀ j < k, t+j ∈ H

def copiesOf (S : Set ℕ) (k : ℕ) := {t | ∀ j < k, j ∈ S → t+j ∈ S}

def Repeats (S : Set ℕ) := Syndetic S ∧ ∀ k, Syndetic (copiesOf S k)

theorem segment (a : Thick H) (k b : ℕ) : ∃ t ≥ b, ∀ j < k, t+j ∈ H := by
  obtain ⟨v,h⟩ := a (b+k)
  exact ⟨v+b,by omega,fun j q => by rw [Nat.add_assoc];exact h _ (by omega)⟩

def part (J : Set ℕ) := {i | i ∈ target ∧ stage i ∈ J}

theorem repeats_hit (p : Repeats S) (c : ∀ h, ∃ n ≥ h, n ∈ J) :
    (S ∩ part J).Nonempty := by
  obtain ⟨⟨h,w⟩,g⟩ := p
  obtain ⟨n,l,y⟩ := c h
  let k := start (n+1)
  obtain ⟨b,v⟩ := eventually_in_language k
  obtain ⟨d,a⟩ := g k
  obtain ⟨n',l',y'⟩ := c (b+d+k)
  obtain ⟨t,q,z',f⟩ := a (start n')
  have q0 := order.id_le n'
  have key : ∀ m < k, stage (t+m) = n' := by
    intro m j
    obtain ⟨g0,g1⟩ := placed (t+m)
    have c0 : n' < stage (t+m)+1 := order.lt_iff_lt.mp (by omega)
    have c1 : stage (t+m) < n'+1 := by
      apply order.lt_iff_lt.mp
      rw [start]
      have := lengthens n'
      have := room n'
      have := wide n'
      omega
    omega
  obtain ⟨s,e⟩ := v t (by omega)
  obtain ⟨r,fit,z⟩ := opposite (advance limit_ok s) n
  have j0 := lengthens n
  obtain ⟨u,i,j,o⟩ := w (start n+r)
  let m := u-(start n+r)
  have m1 : m < len n := by dsimp [m];omega
  have y1 : start n+r+m = u := by dsimp [m];omega
  have y2 : u < k := by rw [show k=start n+width n from rfl];omega
  have y3 : stage u = n := by
    apply order.injective
    obtain ⟨a0,b0⟩ := placed u
    have p0 : stage u < n+1 := order.lt_iff_lt.mp (a0.trans_lt y2)
    have p1 : n < stage u+1 := order.lt_iff_lt.mp (lt_of_le_of_lt (by omega) b0)
    exact congrArg start (by omega)
  have eq : mask u = !mask (t+u) := by
    rw [e _ y2]
    have z0 := z m m1
    rw [y1] at z0
    exact z0
  by_cases a0 : mask u = false
  · exact ⟨u,o,a0,y3.symm ▸ y⟩
  have b0 : mask (t+u) = false := by
    cases v0 : mask (t+u)
    · rfl
    rw [v0] at eq
    exact (a0 eq).elim
  have g0 : (t+u) ∈ S := f u y2 o
  exact ⟨t+u,g0,b0,by rwa [key _ y2]⟩

end ThickTimes

#print axioms ThickTimes.room
#print axioms ThickTimes.wide
#print axioms ThickTimes.increases
#print axioms ThickTimes.order
#print axioms ThickTimes.placed
#print axioms ThickTimes.in_stage
#print axioms ThickTimes.full_period
#print axioms ThickTimes.first_copy
#print axioms ThickTimes.opposite
#print axioms ThickTimes.first_periods
#print axioms ThickTimes.wraps
#print axioms ThickTimes.eventually_in_language
#print axioms ThickTimes.segment
#print axioms ThickTimes.repeats_hit
