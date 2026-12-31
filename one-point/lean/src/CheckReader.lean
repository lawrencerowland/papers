import SixNeeded
/-! Check a finite table of reachable transformations. Each representative is named by a positive integer. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {Q I : Type} {D : Reader Q} {m : ℕ} {o : Q → Bool} {x : Q}

theorem list_complete (a : zeroDigit D = id) (v : I → Q → Q)
    (r : ℕ → I) (s : I → ℕ → I)
    (start : ∀ i : Fin D.base, 0 < i.val → ∀ q, D.scan 1 i.val q = v (r i.val) q)
    (step : ∀ j, ∀ i : Fin D.base, ∀ q, D.scan 1 i.val (v j q) = v (s j i.val) q)
    (n : ℕ) : explored D n ⊆ range v := by
  induction n with
  | zero => rw [before_search];exact empty_subset _
  | succ k ih =>
    rw [search_step (identity_settled a)]
    rintro _ (⟨i,l,b,rfl⟩|⟨i,b,f,u,rfl⟩)
    · rw [a,comp_id]
      exact ⟨_,(funext (start ⟨i,b⟩ l)).symm⟩
    obtain ⟨j,rfl⟩ := ih u
    exact ⟨_,(funext (step j ⟨i,b⟩)).symm⟩

theorem check_columns (a : zeroDigit D = id) (v : I → Q → Q)
    (r : ℕ → I) (s : I → ℕ → I)
    (start : ∀ i : Fin D.base, 0 < i.val → ∀ q, D.scan 1 i.val q = v (r i.val) q)
    (step : ∀ j, ∀ i : Fin D.base, ∀ q, D.scan 1 i.val (v j q) = v (s j i.val) q)
    (m : ℕ) (w : I → ℕ) (atWord : ∀ i, 0 < w i ∧ w i < D.base^m ∧
      ∀ q, D.scan m (w i) q = v i q) : range (compressed D) = range v := by
  ext f
  constructor
  · rintro ⟨t,rfl⟩
    have b : partialColumn D t.val ∈ explored D t.val :=
      ⟨_,t.property,Nat.lt_pow_self D.large _,rfl⟩
    have c : compressed D t = partialColumn D t.val := by
      funext q
      rw [compressed,partialColumn,a]
      rfl
    rw [c]
    exact list_complete a v r s start step _ b
  rintro ⟨i,rfl⟩
  obtain ⟨b,g,h⟩ := atWord i
  refine ⟨⟨w i,b⟩,funext fun q => ?_⟩
  rw [compressed,a]
  exact (read_short (identity_first a q) g).trans (h q)

theorem check_sides [Finite Q] (a : zeroDigit D = id) (v : I → Q → Q)
    (e : range (compressed D) = range v) (x : Q) (o : Q → Bool) (l r : I → I)
    (b : ∀ i, (∀ q, v i (v i q) = v i q) →
      (∀ q, v (l i) (v (l i) q) = v (l i) q) ∧
      (∀ q, v (l i) (v i q) = v (l i) q) ∧ o (v (l i) x) = true ∧
      (∀ q, v (r i) (v (r i) q) = v (r i) q) ∧
      (∀ q, v i (v (r i) q) = v (r i) q) ∧ o (v (r i) x) = false) :
    Inside.Strong (positiveDates (days (readerWord D x o))) ∧
      days (readerWord D x o) ∉ central := by
  have j := identity_settled a
  have g := identity_first a x
  refine ⟨(read_strong j g o).mpr ?_,fun h => ?_⟩
  · rintro f ⟨d,u⟩
    obtain ⟨i,rfl⟩ := e.subset d
    obtain ⟨q,w,t,_⟩ := b i (congrFun u)
    exact ⟨_,⟨e.symm.subset (mem_range_self _),funext q⟩,funext w,t⟩
  obtain ⟨f,⟨d,u⟩,k⟩ := (read_returns j g o).mp h
  obtain ⟨i,rfl⟩ := e.subset d
  obtain ⟨_,_,_,q,w,t⟩ := b i (congrFun u)
  exact Bool.false_ne_true (t.symm.trans (k _ ⟨e.symm.subset (mem_range_self _),funext q⟩
    (funext w)))

theorem restore_words (g : firstState D x) (m : ℕ) (r : Q → ℕ)
    (v : ∀ q, r q < D.base^m ∧ D.scan m (r q) q = x) (o : Q → Bool) :
    Uniform (readerWord D x o) := by
  intro n
  let b := D.base^(n+m)
  have p : 0 < b := pow_pos (positive_base D) _
  refine ⟨b+b,fun s => ?_⟩
  let k := s/b+1
  let q := pass D x k
  have y : pass D x (D.base^m*k + r q) = x :=
    (aligned_read g (v q).1 k).trans (v q).2
  have t := Nat.mod_lt s p
  have z := Nat.div_add_mod s b
  have l : D.base^n * r q < b := by
    dsimp only [b]
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (v q).1 (pow_pos (positive_base D) _)
  have e : D.base^n*(D.base^m*k+r q) = b*(s/b)+b + D.base^n*r q := by
    rw [mul_add,←mul_assoc,←pow_add]
    change b*(s/b+1)+_ = _
    rw [mul_add,mul_one]
  refine ⟨_,e.symm ▸ (show s ≤ b*(s/b)+b+D.base^n*r q from
    z.ge.trans ((Nat.add_le_add_left t.le _).trans (Nat.le_add_right _ _))),
    e.symm ▸ (show b*(s/b)+b+D.base^n*r q ≤ s+(b+b) by omega),fun i u => ?_⟩
  have t' := u.trans (Nat.lt_pow_self D.large n)
  simp only [readerWord,comp_apply]
  rw [aligned_read g t',y,read_short g t']

end
end Lens

#print axioms Lens.list_complete
#print axioms Lens.check_columns
#print axioms Lens.check_sides
#print axioms Lens.restore_words
