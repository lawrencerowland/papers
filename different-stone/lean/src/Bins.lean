import Isolation
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith

/- The observer now forgets all order. A row assigns an integer to
   each raw letter. A reader returns the sum in each of its bins.
   If each letter takes at most q levels, a convex cost exposes a row. -/
open Finset
open scoped BigOperators Classical
namespace Bins
variable {I : Type*} [Fintype I] {q : ℕ} {w z : I → ℤ} {S A : Finset (I → ℤ)}

def totals {J : Type*} [DecidableEq J] (c : I → J) (w : I → ℤ) (b : J) : ℤ :=
  ∑ i ∈ univ.filter (fun i => c i = b), w i

def Hidden (q : ℕ) (S : Finset (I → ℤ)) :=
  ∀ w ∈ S, ∀ c : I → Fin q, ∃ z ∈ S, z ≠ w ∧ totals c z = totals c w

def Includes (q : ℕ) (S A : Finset (I → ℤ)) :=
  ∀ w ∈ S, ∀ c : I → Fin q, ∃ z ∈ A, totals c z = totals c w

def cut (T : Finset ℤ) (x : ℤ) := (T.filter fun t => t < x).card

def cost (T : Finset ℤ) (x : ℤ) : ℤ := ∑ t ∈ T, 2 * max (x - t) 0

def grad (x t : ℤ) : ℤ := (if t < x then 2 else 0) + (if t = x then 1 else 0)

theorem slope {x : ℤ} {T : Finset ℤ} (h : x ∈ T) :
    ∑ t ∈ T, grad x t = 2 * (cut T x : ℤ) + 1 := by
  have base : (∑ t ∈ T, if t < x then (2:ℤ) else 0) = 2*(cut T x : ℤ) := by
    rw [←sum_filter]
    simp [cut,mul_comm]
  simp only [grad,sum_add_distrib,base]
  simp [h]

theorem strict {x : ℤ} {T : Finset ℤ} (h : x ∈ T) (y : ℤ) (ne : y ≠ x) :
    (2 * (cut T x : ℤ) + 1) * (y-x) < cost T y - cost T x := by
  unfold cost
  rw [←slope h,sum_mul,←sum_sub_distrib]
  refine sum_lt_sum ?_ ⟨x,h,?_⟩
  · intro t _
    unfold grad
    split_ifs <;> omega
  · simp only [grad,lt_self_iff_false,if_false,if_true,zero_add,one_mul]
    omega

theorem test {J : Type*} [Fintype J] [DecidableEq J]
    (c : I → J) (f : J → ℤ) (e : totals c z = totals c w) :
    (∑ i, f (c i) * (z i - w i)) = 0 := by
  rw [←sum_fiberwise univ c]
  apply sum_eq_zero
  intro j _
  calc
    _ = ∑ i ∈ univ.filter (fun i => c i = j), f j * (z i - w i) := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = f j * (totals c z j - totals c w j) := by
      rw [←mul_sum,sum_sub_distrib]; rfl
    _ = 0 := by rw [e,sub_self,mul_zero]

def levels (S : Finset (I → ℤ)) (i : I) := S.image fun w => w i

theorem branching (s : S.Nonempty) (hid : Hidden q S) :
    ∃ i, q+1 ≤ (levels S i).card := by
  by_contra! few
  let C := fun w : I → ℤ => ∑ i, cost (levels S i) (w i)
  obtain ⟨x,hx,best⟩ := exists_max_image S C s
  have hit (i) : x i ∈ levels S i := mem_image_of_mem _ hx
  have small (i) : cut (levels S i) (x i) < q :=
    lt_of_lt_of_le (card_lt_card (filter_ssubset.mpr ⟨x i,hit i,lt_irrefl _⟩))
      (Nat.le_of_lt_succ (few i))
  let c : I → Fin q := fun i => ⟨_,small i⟩
  obtain ⟨y,hy,ne,e⟩ := hid x hx c
  have zero := test c (fun j => 2*(j.val : ℤ)+1) e
  obtain ⟨k,d⟩ := Function.ne_iff.mp ne
  have gain : (∑ i, (2 * (cut (levels S i) (x i) : ℤ) + 1) * (y i - x i)) <
      ∑ i, (cost (levels S i) (y i) - cost (levels S i) (x i)) := by
    refine sum_lt_sum ?_ ⟨k,mem_univ _,strict (hit k) _ d⟩
    intro i _
    by_cases diff : y i = x i
    · simp [diff]
    exact le_of_lt (strict (hit i) _ diff)
  change (∑ i, (2 * (cut (levels S i) (x i) : ℤ) + 1) * (y i - x i)) = 0 at zero
  rw [zero,sum_sub_distrib] at gain
  exact not_lt_of_ge (best _ hy) (sub_pos.mp gain)

noncomputable def single (i : I) (c : I → Fin q) (j : I) : Fin (q+1) :=
  if j = i then 0 else (c j).succ

theorem read_here (i : I) (c : I → Fin q) :
    totals (single i c) w 0 = w i := by
  have eq : univ.filter (fun j => single i c j = 0) = {i} := by
    ext j
    by_cases h : j = i <;> simp [single,h,Fin.succ_ne_zero]
  rw [totals,eq,sum_singleton]

theorem restore (i : I) (c : I → Fin q) (b : Fin q) :
    totals c w b = totals (single i c) w b.succ + if c i = b then w i else 0 := by
  have u : (∑ j, if j = i then (if c j = b then w j else 0) else 0) =
      if c i = b then w i else 0 := by simp
  rw [←u,totals,totals,sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j = i <;> simp [h,single,Ne.symm (Fin.succ_ne_zero b)]

theorem same (i : I) {c : I → Fin q} (m : totals (single i c) z = totals (single i c) w) :
    z i = w i ∧ totals c z = totals c w := by
  have agree := congrFun m 0
  rw [read_here,read_here] at agree
  refine ⟨agree,funext (fun b => ?_)⟩
  rw [restore i c b,restore (w:=w) i c b,m,agree]

noncomputable def group (S : Finset (I → ℤ)) (i : I) (x : ℤ) := S.filter fun w => w i = x

theorem nonempty {i : I} {x : ℤ} (hx : x ∈ levels S i) :
    (group S i x).Nonempty := by
  obtain ⟨w,hw,eq⟩ := mem_image.mp hx
  exact ⟨w,mem_filter.mpr ⟨hw,eq⟩⟩

theorem group_hidden (h : Hidden (q+1) S) (i : I) (x : ℤ) :
    Hidden q (group S i x) := by
  intro w hw c
  obtain ⟨u,v⟩ := mem_filter.mp hw
  obtain ⟨z,hz,d,m⟩ := h _ u (single i c)
  exact ⟨z,mem_filter.mpr ⟨hz,(same i m).1.trans v⟩,d,(same i m).2⟩

theorem group_cover (h : Includes (q+1) S A) (i : I) (x : ℤ) :
    Includes q (group S i x) (group A i x) := by
  intro w hw c
  obtain ⟨u,v⟩ := mem_filter.mp hw
  obtain ⟨z,hz,m⟩ := h _ u (single i c)
  exact ⟨z,mem_filter.mpr ⟨hz,(same i m).1.trans v⟩,(same i m).2⟩

theorem subsum (S A : Finset (I → ℤ)) (i : I) :
    ∑ x ∈ levels S i, (group A i x).card ≤ A.card := by
  have h : ∑ x ∈ levels S i, (group A i x).card = (A.filter fun w => w i ∈ levels S i).card :=
    sum_card_fiberwise_eq_card_filter A (levels S i) (fun w => w i)
  exact h.le.trans (card_filter_le ..)

theorem factorial (pos : 0 < q) (s : S.Nonempty) (h : Hidden q S) :
    (q+1).factorial ≤ S.card := by
  induction q generalizing S with
  | zero => omega
  | succ q ih =>
    obtain ⟨i,n⟩ := branching s h
    by_cases b : q = 0
    · subst q
      exact n.trans card_image_le
    calc
      _ = (q+1+1) * (q+1).factorial := Nat.factorial_succ _
      _ ≤ (levels S i).card * (q+1).factorial := Nat.mul_le_mul_right _ n
      _ = ∑ _x ∈ levels S i, (q+1).factorial := by simp
      _ ≤ ∑ x ∈ levels S i, (group S i x).card := by
        exact sum_le_sum fun _ hx => ih (by omega) (nonempty hx) (group_hidden h i _)
      _ ≤ S.card := subsum S S i

theorem half (pos : 0 < q) (s : S.Nonempty) (h : Hidden q S) (c : Includes q S A) :
    (q+1).factorial ≤ 2 * A.card := by
  induction q generalizing S A with
  | zero => omega
  | succ q ih =>
    by_cases b : q = 0
    · subst q
      obtain ⟨w,hw⟩ := s
      obtain ⟨z,hz,_⟩ := c _ hw (fun _ => ⟨0,pos⟩)
      have k : 0 < A.card := card_pos.mpr ⟨z,hz⟩
      change 2 ≤ 2 * A.card
      omega
    obtain ⟨i,n⟩ := branching s h
    calc
      _ = (q+1+1) * (q+1).factorial := Nat.factorial_succ _
      _ ≤ (levels S i).card * (q+1).factorial := Nat.mul_le_mul_right _ n
      _ = ∑ _x ∈ levels S i, (q+1).factorial := by simp
      _ ≤ ∑ x ∈ levels S i, 2 * (group A i x).card := by
        exact sum_le_sum fun _ hx => ih (by omega) (nonempty hx) (group_hidden h i _) (group_cover c i _)
      _ ≤ 2 * A.card := by
        rw [←mul_sum]
        exact Nat.mul_le_mul_left _ (subsum S A i)

end Bins

#print axioms Bins.slope
#print axioms Bins.strict
#print axioms Bins.test
#print axioms Bins.branching
#print axioms Bins.read_here
#print axioms Bins.restore
#print axioms Bins.same
#print axioms Bins.nonempty
#print axioms Bins.group_hidden
#print axioms Bins.group_cover
#print axioms Bins.subsum
#print axioms Bins.factorial
#print axioms Bins.half
