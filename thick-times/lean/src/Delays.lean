import TimeSet
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

/- There is a common delay for placing any two short words
   together. Copy r in the plain run and copy r in the spaced
   run are run l+r apart, with numbering starting at zero. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}

theorem at_front (h : j < len n) (a : r ≤ 2*len n) :
    block (n+1) (r*len n+j) = block n j := by
  rcases a.eq_or_lt with e|e
  · rw [e]
    simpa [side,spaced,run,flip] using
      (spaced_copy false (show 0 ≤ 2*len n by omega) j h)
  simpa [side,flip] using plain_copy false e j h

theorem next_pair (a : r ≤ 2*len n) :
    ∃ u v, v = u + (run (len n)+r) ∧
      u+len n ≤ len (n+1) ∧ v+len n ≤ len (n+1) ∧
      copy (block (n+1)) u (block n) 0 (len n) ∧
      copy (block (n+1)) v (block n) 0 (len n) := by
  let l := len n
  let u := r*l
  have h : spaced l r = u + (run l+r) := by
    rw [spaced,Nat.mul_add,Nat.mul_one]
    dsimp only [u]
    omega
  have f : spaced l r+l ≤ len (n+1) :=
    (spaced_fits a).trans (by rw [len];omega)
  refine ⟨u,spaced l r,h,by dsimp only [l] at *;omega,f,?_,?_⟩
  · exact fun j b => by rw [Nat.zero_add];exact at_front b a
  intro j b
  simpa [side,flip,l] using spaced_copy false a j b

def lag (l : ℕ) := run l+l

theorem bridge (a : p+m ≤ len n) (e : q+k ≤ len n) :
    ∃ u, u+m ≤ len (n+1) ∧ u+lag (len n)+k ≤ len (n+1) ∧
      copy (block (n+1)) u (block n) p m ∧
      copy (block (n+1)) (u+lag (len n)) (block n) q k := by
  let r := len n+p-q
  obtain ⟨x,y,b,h,c,v,w⟩ := next_pair (show r ≤ 2*len n by dsimp [r];omega)
  have key : x+p+lag (len n) = y+q := by dsimp only [lag,r] at *;omega
  refine ⟨x+p,by omega,by omega,fun j l => ?_,?_⟩
  · rw [Nat.add_assoc];simpa using v (p+j) (by omega)
  rw [key]
  intro j l
  rw [Nat.add_assoc]
  simpa using w (q+j) (by omega)

theorem all_in_one (k : ℕ) :
    ∃ n, ∀ m ≥ n, ∀ t, ∃ u, u+k ≤ len m ∧ copy limitWord t (block m) u k := by
  let window := fun t (j : Fin k) => limitWord (t+j.val)
  have s : ∀ e : range window, ∃ u, window u = e.val := fun e => e.property
  choose u p using s
  obtain ⟨b,z⟩ := (finite_range u).bddAbove
  refine ⟨b+k,fun m h t => ?_⟩
  let e : range window := ⟨_,mem_range_self t⟩
  have f := z (mem_range_self e)
  have l := lengthens m
  refine ⟨u e,by omega,fun j a => ?_⟩
  rw [←agrees (by omega : u e+j < len m)]
  exact (congrFun (p e) ⟨j,a⟩).symm

end ThickTimes

/- A thick set supplies a long interval. In it choose a
   delay which works simultaneously for every prospective
   continuation. Only after this choice do we look at the
   actual mask there and pick the corresponding continuation. -/
open Set Function
namespace ThickTimes

variable {n m k l b t i j r s u v p q a d : ℕ}
variable {X Y Z : Word} {c : Bool}
variable {A S B H J : Set ℕ}

theorem many_delays (p0 : admits X) (m k : ℕ) :
    ∃ w, ∀ b, ∃ t, b ≤ t ∧ t ≤ b+w ∧
      ∀ u, ∃ v, copy limitWord v X 0 m ∧ copy limitWord (v+t) limitWord u k := by
  obtain ⟨n,a⟩ := all_in_one k
  obtain ⟨r,f⟩ := all_in_one m
  obtain ⟨z,y⟩ := p0 m
  let d := max n r
  obtain ⟨p,l,g⟩ := f d (le_max_right ..) z
  obtain ⟨w,h⟩ := happens limit_ok (len (d+1))
  refine ⟨w+lag (len d),fun b => ?_⟩
  obtain ⟨s,c,e,j⟩ := h b
  refine ⟨s+lag (len d),by omega,by omega,fun u => ?_⟩
  obtain ⟨q,L,G⟩ := a d (le_max_left ..) u
  obtain ⟨v,t,b1,b2,b3⟩ := bridge l L
  refine ⟨v,fun i H => ?_,fun i H => ?_⟩
  · rw [agrees (n:=d+1) (by omega : v+i < len (d+1)),b2 i H,←g i H,←y i H]
  have E := j (v+lag (len d)+i) (by omega)
  rw [Nat.zero_add,agrees (n:=d+1) (by omega : v+lag (len d)+i < len (d+1)),b3 i H,←G i H] at E
  rw [show v+(s+lag (len d))+i=s+(v+lag (len d)+i) by omega]
  exact E

theorem extend (p : admits X) (a : Thick H) (m k : ℕ) :
    ∃ t Y, admits Y ∧ copy Y 0 X 0 m ∧ copy Y t mask t k ∧ ∀ j < k, t+j ∈ H := by
  obtain ⟨b,z⟩ := eventually_in_language k
  obtain ⟨w,h⟩ := many_delays p m k
  obtain ⟨s,q,u⟩ := segment a (k+w) b
  obtain ⟨t,t0,t1,e⟩ := h s
  obtain ⟨r,f⟩ := z t (by omega)
  obtain ⟨v,g,l⟩ := e r
  refine ⟨t,read limitWord v,advance limit_ok v,fun j d => ?_,fun j d => ?_,fun j d => ?_⟩
  · simpa only [read,Nat.zero_add] using g j d
  · simp only [read,←Nat.add_assoc]
    exact (l j d).trans (f j d).symm
  rw [show t+j=s+(t-s+j) by omega]
  exact u _ (by omega)

end ThickTimes

#print axioms ThickTimes.at_front
#print axioms ThickTimes.next_pair
#print axioms ThickTimes.bridge
#print axioms ThickTimes.all_in_one
#print axioms ThickTimes.many_delays
#print axioms ThickTimes.extend
