import History
open Set Function
namespace Feedback
variable {n m k l b t i j r s u v p q a d h z : ℕ}
variable {A B R E D U V : Set ℕ+}
variable {P Q Y : Block} {Dly : Block → ℕ} {x y zed : Tape} {F : Finset Block}

def cut (y : Tape) (t : ℕ) : Tape := fun j => y (t+j)

theorem slice (y : Tape) (a b : ℕ) : cut (cut y a) b = cut y (a+b) := by
  funext i
  simp only [cut,add_assoc]

/- Every prefix of x occurs in y with bounded gaps. -/
def language (y : Tape) :=
  {x : Tape | ∀ k : ℕ, ∃ h : ℕ, ∀ t : ℕ, ∃ s : ℕ, t ≤ s ∧ s < t+h ∧
    ∀ i < k, y (s+i) = x i}

theorem recurs (w : estimate R Dly) : reading w ∈ language (reading w) := by
  intro k
  let P := (book w k).last
  let h := span Dly P
  refine ⟨h,fun t => ?_⟩
  let m := max k (t+h)
  have b : t+h ≤ (book w m).last.size :=
    le_trans (le_max_right _ _) (long w m).le
  obtain ⟨s,p,q,u⟩ := (earlier w (show k ≤ m from le_max_left _ _)).inside t (t+h) b le_rfl
  have z := long w k
  refine ⟨s,p,by omega,fun i l => ?_⟩
  rw [stable w (n:=m) (by omega),u i (by omega),stable w (n:=k) (by omega)]

theorem live (p : rich syndetic R) :
    ∃ y : Tape, y ∈ language y ∧ y 0 = true ∧ ∀ i : ℕ+, y i.val = true → i ∈ R := by
  obtain ⟨_,w⟩ := have_estimate p
  exact ⟨_,recurs w,reading_zero w,reading_allowed w⟩

theorem forward (h : x ∈ language y) (a : ℕ) : cut x a ∈ language y := by
  intro k
  obtain ⟨w,f⟩ := h (a+k)
  refine ⟨w+a,fun t => ?_⟩
  obtain ⟨s,p,e,g⟩ := f t
  refine ⟨s+a,by omega,by omega,fun i d => ?_⟩
  rw [Nat.add_assoc,cut]
  exact g (a+i) (by omega)

theorem frequent_in (p : x ∈ language zed) (q : y ∈ language zed) (k : ℕ) :
    ∃ t : ℕ+, ∀ i < k, x (t.val+i) = y i := by
  obtain ⟨w,f⟩ := q k
  obtain ⟨_,z⟩ := p (w+k+1)
  obtain ⟨s,_,_,a⟩ := z 0
  obtain ⟨u,l,b,g⟩ := f (s+1)
  refine ⟨⟨u-s,by omega⟩,fun i d => ?_⟩
  change x (u-s+i) = _
  rw [← a _ (by omega : u-s+i < w+k+1),show s+(u-s+i) = u+i by omega,g i d]

end Feedback

#print axioms Feedback.slice
#print axioms Feedback.recurs
#print axioms Feedback.live
#print axioms Feedback.forward
#print axioms Feedback.frequent_in
