import ReaderSearch
/-! The first equality of consecutive finite search stages certifies completeness. It also suffices to test equality of the infinite output words. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {Q : Type} {b n m i j t d k r : ℕ} {x y : Q} {w : Word}
variable {A : ℕ → Q → Q} {o : Q → Bool}
variable {D : Reader Q}

theorem search_mono (D : Reader Q) : Monotone (explored D) := by
  rintro m n h _ ⟨t,p,u,rfl⟩
  exact ⟨t,p,u.trans_le (Nat.pow_le_pow_right (positive_base D) h),rfl⟩

theorem search_stops [Finite Q] (D : Reader Q) :
    ∃ n, explored D (n+1) = explored D n := by
  have s {i j : ℕ} (v : i < j) (e : explored D i = explored D j) :
      ∃ n, explored D (n+1) = explored D n := by
    exact ⟨i,Subset.antisymm ((search_mono D v).trans e.symm.subset)
      (search_mono D (Nat.le_succ _))⟩
  obtain ⟨i,j,h,g⟩ := Finite.exists_ne_map_eq_of_infinite (explored D)
  exact (lt_or_gt_of_ne h).elim (fun u => s u g) (fun u => s u g.symm)

theorem search_final (l : settled D) (e : explored D (n+1) = explored D n)
    (u : 0 < t) : partialColumn D t ∈ explored D n := by
  have a (k : ℕ) : explored D (n+k) = explored D n := by
    induction k with
    | zero => rfl
    | succ j ih => rw [Nat.add_succ,search_step l,ih,←search_step l,e]
  have g : partialColumn D t ∈ explored D t := ⟨t,u,Nat.lt_pow_self D.large t,rfl⟩
  exact (a t).subset (search_mono D (Nat.le_add_left t n) g)

theorem search_table (l : settled D) (e : explored D (n+1) = explored D n) :
    range (compressed D) = (fun f => zeroDigit D ∘ f) '' explored D n := by
  ext g
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,search_final l e t.property,rfl⟩
  rintro ⟨_,⟨t,u,_,rfl⟩,rfl⟩
  exact ⟨⟨t,u⟩,rfl⟩

theorem search_words (l : settled D) (e : explored D (n+1) = explored D n)
    (a : firstState D x) (b : firstState D y) (o : Q → Bool) :
    readerWord D x o = readerWord D y o ↔ o x = o y ∧ ∀ f ∈ explored D n, o (f x) = o (f y) := by
  have g (x) (h : firstState D x) (t : ℕ) :
      o (partialColumn D t x) = readerWord D x o t := by
    unfold partialColumn
    rw [show zeroDigit D x = x from h 1]
    rfl
  have z (x) (h : firstState D x) : readerWord D x o 0 = o x := congrArg o (h 0)
  constructor
  · intro v
    refine ⟨(z x a).symm.trans ((congrFun v 0).trans (z y b)),?_⟩
    rintro _ ⟨t,_,_,rfl⟩
    rw [g x a,g y b,v]
  rintro ⟨u,w⟩
  funext t
  by_cases v : t=0
  · rw [v,z x a,z y b,u]
  rw [←g x a,←g y b]
  exact w _ (search_final l e (Nat.pos_of_ne_zero v))
end
end Lens

#print axioms Lens.search_mono
#print axioms Lens.search_stops
#print axioms Lens.search_final
#print axioms Lens.search_table
#print axioms Lens.search_words
