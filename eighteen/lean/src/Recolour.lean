import WindowsCoin

/-! Complement only the three-quarter stream. The order of the
streams remains (output,input) in both orientations. -/
namespace Eighteen
open Classical
noncomputable section

def changePair (d : Bool) (a : Toss) : Toss := (flip d a.1, flip (!d) a.2)
def recode (d : Bool) (p : Mass) : Mass := fun w => p (w.map (changePair d))

variable {p : Mass} {out inp : Bool → ℝ} {f g : Toss → Bool} {n : ℕ}

theorem twice (d b : Bool) : flip d (flip d b) = b := by
  cases d <;> cases b <;> rfl

theorem undo (d : Bool) (w : Word) :
    (w.map (changePair d)).map (changePair d) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons,ih,changePair,twice,Prod.mk.eta]

theorem output_flip (d : Bool) (p : Mass) (xs : List Bool) :
    marginal xs (recode d p) = marginal (xs.map (flip d)) p := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,marginal,marginal,← ih]
    congr 1
    funext w
    cases d <;> simp [recode,changePair,flip,add_comm]

theorem product_flip (d : Bool) (out : Bool → ℝ) (xs : List Bool) :
    product out (xs.map (flip d)) = product (fun b => out (flip d b)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,product,product,ih]

theorem recovers (d : Bool) (h : Law out inp p) :
    Law (fun b => out (flip d b)) (fun b => inp (flip (!d) b)) (recode d p) := by
  constructor
  · exact h.unit
  · intro w; exact h.nonneg _
  · intro w
    have u := h.forget (w.map (changePair d))
    cases d <;> simp [recode,changePair,flip] at u ⊢ <;> linarith
  · intro w z
    have u := h.fresh (w.map (changePair d)) (flip (!d) z)
    cases d <;> simp [recode,changePair,flip] at u ⊢ <;> linarith
  · intro xs
    rw [output_flip,h.iid,product_flip]

theorem to_quarter (d : Bool) (h : Law (bias d) (bias (!d)) p) :
    Law quarter quarter (recode d p) := by
  simpa only [bias,twice] using recovers d h

theorem changed (d : Bool) (e : ∀ a, f a = g (changePair d a))
    (h : Bound p f n) : Bound (recode d p) g n := by
  intro w l u
  have y := h (w.map (changePair d)) (by simpa using l) u
  obtain ⟨v,i,j,k,z,m,a,b,c⟩ := y
  refine ⟨v.map (changePair d),_,_,_,z.map (changePair d),?_,
    (e i).symm.trans a,(e j).symm.trans b,(e k).symm.trans c⟩
  simpa only [List.map_append,List.map_cons,undo] using congrArg (List.map (changePair d)) m

theorem agree_hit (d : Bool) (a : Toss) : agree a = hit (changePair d a) := by
  rcases a with ⟨_|_,_|_⟩ <;> cases d <;> rfl

theorem hit_agree (d : Bool) (a : Toss) : hit a = agree (changePair d a) := by
  rcases a with ⟨_|_,_|_⟩ <;> cases d <;> rfl

end
end Eighteen
