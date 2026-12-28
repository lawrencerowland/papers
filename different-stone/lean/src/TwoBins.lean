import Merge

/- The cost of changing both catalogues, allowing overlap.
   At a disputed coordinate each level needs a large class.
   The equality case would make all differences between two distinct
   rows point the same way, even though their totals coincide. -/
open Finset
open scoped Classical BigOperators
namespace Bins
variable {I : Type*} [Fintype I] {q : ℕ} {w z u : I → ℤ} {A B : Finset (I → ℤ)} {i j : I}

structure Both (q : ℕ) (A B : Finset (I → ℤ)) : Prop where
  ab : Includes q A B
  ba : Includes q B A

theorem Both.price (p : Both (q+1) A B) (pos : 0 < q)
    (h : w ∈ A \ B) (i : I) : q*(q+1) ≤ 2 * (group B i (w i)).card := by
  obtain ⟨hw,no⟩ := mem_sdiff.mp h
  exact alone pos (w:=w) (fun m => no (mem_filter.mp m).1)
    ((group_cover p.ab i (w i)) w (mem_filter.mpr ⟨hw,rfl⟩))

theorem Both.other (p : Both (q+1) A B) (pos : 0 < q)
    (h : w ∈ A \ B) (i : I)
    (no : ¬∃ u ∈ B \ A, u i = w i) :
    q*(q+1) < 2 * (group A i (w i)).card := by
  apply lt_of_le_of_lt (p.price pos h i)
  have sub : group B i (w i) ⊆ group A i (w i) := by
    intro y hy
    obtain ⟨yb,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨by_contradiction fun a => no ⟨y,mem_sdiff.mpr ⟨yb,a⟩,e⟩,e⟩
  have lt : (group B i (w i)).card < (group A i (w i)).card := by
    apply card_lt_card ((ssubset_iff_of_subset sub).mpr ?_)
    obtain ⟨wa,wb⟩ := mem_sdiff.mp h
    exact ⟨w,mem_filter.mpr ⟨wa,rfl⟩,fun m => wb (mem_filter.mp m).1⟩
  omega

theorem Both.split (p : Both (q+1) A B) (pos : 0 < q) (small : A.card ≤ q*(q+1))
    (hw : w ∈ A \ B) (hz : z ∈ B \ A) (d : w i ≠ z i) :
    2 * (group A i (w i)).card = q*(q+1) ∧
    (∃ u ∈ B \ A, u i = w i) ∧
    (∀ y ∈ A, y i = w i ∨ y i = z i) := by
  have rev : Both (q+1) B A := ⟨p.ba,p.ab⟩
  have h := rev.price pos hz i
  have sub : group A i (w i) ∪ group A i (z i) ⊆ A :=
    union_subset (filter_subset ..) (filter_subset ..)
  have dis : Disjoint (group A i (w i)) (group A i (z i)) := by
    apply disjoint_left.mpr
    intro y l r
    exact d ((mem_filter.mp l).2.symm.trans (mem_filter.mp r).2)
  have eq := card_union_of_disjoint dis
  have le := card_le_card sub
  have extra : ∃ u ∈ B \ A, u i = w i := by
    by_contra no
    have := p.other pos hw i no
    omega
  obtain ⟨u,hu,e⟩ := extra
  have g := rev.price pos hu i
  rw [e] at g
  refine ⟨by omega,⟨u,hu,e⟩,?_⟩
  have r := eq_of_subset_of_card_le sub (by omega)
  intro y m
  have k : y ∈ group A i (w i) ∪ group A i (z i) := by rw [r]; exact m
  rcases mem_union.mp k with h|h
  · exact Or.inl (mem_filter.mp h).2
  exact Or.inr (mem_filter.mp h).2

theorem necessary (pos : 0 < q) (no : u ∉ A)
    (all : ∀ f : I → Fin q, ∃ z ∈ A, totals f z = totals f u)
    (n : 2 * A.card = q*(q+1)) (hw : w ∈ A) :
    ∃ c : I → Fin q, totals c w = totals c u ∧ ∀ z ∈ A, totals c z = totals c u → z = w := by
  have small : ¬∀ f : I → Fin q, ∃ z ∈ A.erase w, totals f z = totals f u := by
    intro h
    have a := alone pos (fun m => no (mem_of_mem_erase m)) h
    have b := card_erase_add_one hw
    omega
  push_neg at small
  obtain ⟨c,r⟩ := small
  have key (z) (m : z ∈ A) (e : totals c z = totals c u) : z = w :=
    by_contradiction fun d => r z (mem_erase.mpr ⟨d,m⟩) e
  obtain ⟨z,hz,e⟩ := all c
  rw [key z hz e] at e
  exact ⟨c,e,key⟩

/- The same new mark at two selected indices. -/
noncomputable def both (i j : I) (c : I → Fin q) (k : I) : Fin (q+1) :=
  if k = i ∨ k = j then 0 else (c k).succ

theorem at_pair (ne : i ≠ j) (c : I → Fin q) :
    totals (both i j c) w 0 = w i + w j := by
  have t : univ.filter (fun k => both i j c k = 0) = {i,j} := by
    ext k
    simp only [mem_filter,mem_univ,true_and,both,mem_insert,mem_singleton]
    by_cases h : k = i ∨ k = j <;> simp only [h,if_true,if_false,Fin.succ_ne_zero]
  rw [totals,t,sum_pair ne]

theorem after_pair {c : I → Fin q} (e : totals (both i j c) z = totals (both i j c) u)
    (a : z i = u i) (b : z j = u j) : totals c z = totals c u := by
  funext d
  have k := congrFun e d.succ
  have f (w : I → ℤ) : totals c w d = totals (both i j c) w d.succ +
      ∑ l : I, if (l = i ∨ l = j) ∧ c l = d then w l else 0 := by
    rw [totals,totals,sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro l _
    by_cases h : l = i ∨ l = j <;> simp [both,h,Ne.symm (Fin.succ_ne_zero d)]
  rw [f z,f u,k]
  congr 1
  apply sum_congr rfl
  intro l _
  split
  · next h => rcases h.1 with rfl|rfl <;> assumption
  rfl

theorem same_direction (e : ∑ l, w l = ∑ l, u l) (d : w ≠ u)
    (a b : ℤ) (diff : a ≠ b) (steps : ∀ j, w j ≠ u j → b + w j = a + u j) : False := by
  obtain ⟨k,n⟩ := Function.ne_iff.mp d
  rcases lt_or_gt_of_ne diff with l|l
  · have low (j) (_ : j ∈ (univ : Finset I)) : w j ≤ u j := by
      by_cases h : w j = u j
      · exact h.le
      have := steps j h
      omega
    have := steps k n
    exact ne_of_lt (sum_lt_sum low ⟨k,mem_univ _,by omega⟩) e
  · have low (j) (_ : j ∈ (univ : Finset I)) : u j ≤ w j := by
      by_cases h : w j = u j
      · exact h.ge
      have := steps j h
      omega
    have := steps k n
    exact ne_of_lt (sum_lt_sum low ⟨k,mem_univ _,by omega⟩) e.symm

theorem two_sides (pos : 0 < q) (p : Both (q+1) A B) (hw : w ∈ A \ B) (hz : z ∈ B \ A) :
    q*(q+1)+1 ≤ A.card := by
  by_contra! lt
  have small : A.card ≤ q*(q+1) := by omega
  have diff : w ≠ z := fun e => (mem_sdiff.mp hw).2 (e.symm ▸ (mem_sdiff.mp hz).1)
  obtain ⟨i,d⟩ := Function.ne_iff.mp diff
  obtain ⟨n,⟨u,hu,eq⟩,two⟩ := p.split pos small hw hz d
  obtain ⟨wa,_⟩ := mem_sdiff.mp hw
  obtain ⟨ub,ua⟩ := mem_sdiff.mp hu
  have hm := (group_cover p.ba i (w i)) u (mem_filter.mpr ⟨ub,eq⟩)
  have no : u ∉ group A i (w i) := fun h => ua (mem_filter.mp h).1
  obtain ⟨c,m,only⟩ := necessary pos no hm n (mem_filter.mpr ⟨wa,rfl⟩)
  apply same_direction (w:=w) (u:=u) (conserve m) (fun e => ua (e ▸ wa)) _ _ d
  intro j ne
  have ij : i ≠ j := by rintro rfl; exact ne eq.symm
  obtain ⟨v,hv,e⟩ := p.ba u ub (both i j c)
  have t := congrFun e 0
  rw [at_pair ij,at_pair ij,eq] at t
  have l : v i ≠ w i := by
    intro f
    have g : v j = u j := by omega
    have b := only v (mem_filter.mpr ⟨hv,f⟩) (after_pair e (f.trans eq.symm) g)
    exact ne ((congrFun b.symm _).trans g)
  have r : v j ≠ u j := by omega
  have left := (two v hv).resolve_left l
  have right := ((p.split pos small hw hu ne).2.2 v hv).resolve_right r
  omega

end Bins

#print axioms Bins.Both.price
#print axioms Bins.Both.other
#print axioms Bins.Both.split
#print axioms Bins.necessary
#print axioms Bins.at_pair
#print axioms Bins.after_pair
#print axioms Bins.same_direction
#print axioms Bins.two_sides
