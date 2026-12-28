import Blocks
import Mathlib.Data.Finset.Lattice
open Set Function
namespace Feedback
variable {n m k l b t i j r s u v p q a d h z : ℕ}
variable {A B R E D U V : Set ℕ+}
variable {P Q Y : Block} {Dly : Block → ℕ} {x y zed : Tape} {F : Finset Block}

def chain (Dly : Block → ℕ) (F : Finset Block) :=
  ∀ P ∈ F, ∀ Q ∈ F, P.size ≤ Q.size → carries Dly P Q

def blank : Tape := fun _ => false

def paste (x y : Tape) (Q : Block) (s : ℕ) : Tape := fun i =>
  if i < s then x i else if i < s+Q.size then Q.word (i-s) else y i

theorem puts (x y : Tape) (Q : Block) (s : ℕ) : matchAt (paste x y Q s) Q s := by
  intro i e
  simp [paste,show ¬s+i<s by omega,e]

theorem paste_allowed (p : allowed R x l s) (q : allowed R y (s+Q.size) r)
    (w : fits R Q s) : allowed R (paste x y Q s) l r := by
  intro t a b k
  unfold paste at k
  split_ifs at k with e f
  · exact p t a e k
  · have h := w (t-s) (by omega) k
    rwa [show s+(t-s)=t by omega] at h
  · exact q t (by omega) b k

theorem paste_covers (g : l ≤ s) (h : s+Q.size ≤ r)
    (large : ∀ P ∈ F, ∀ u, l ≤ u → u+P.size ≤ r → fits R P u → carries Dly P Q)
    (p : covers Dly R F x l s) (q : covers Dly R F y (s+Q.size) r) :
    covers Dly R F (paste x y Q s) l r := by
  refine merge g h (puts _ _ _ _) large (copy_covers p ?_) (copy_covers q ?_)
  · intro i _ e
    simp [paste,e]
  intro i a _
  simp [paste,show ¬i<s by omega,show ¬i<s+Q.size by omega]

/- Fill a free interval by placing an admissible block of
   maximal size and recursing on the two smaller intervals. -/
theorem fill (w : chain Dly F) (R : Set ℕ+) (l r : ℕ) :
    ∃ x, allowed R x l r ∧ covers Dly R F x l r := by
  classical
  suffices ∀ k l r : ℕ, r-l ≤ k → ∃ x, allowed R x l r ∧ covers Dly R F x l r from
    this _ l r le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro l r v
    let W := F.filter (fun P => ∃ u, l ≤ u ∧ u+P.size ≤ r ∧ fits R P u)
    by_cases e : W.Nonempty
    · obtain ⟨Q,b,c⟩ := W.exists_max_image Block.size e
      obtain ⟨b',s,g,h,t⟩ := Finset.mem_filter.mp b
      have := Q.big
      obtain ⟨x,ax,bx⟩ := ih (s-l) (by omega) l s le_rfl
      obtain ⟨y,ay,cy⟩ := ih (r-(s+Q.size)) (by omega) (s+Q.size) r le_rfl
      refine ⟨_,paste_allowed ax ay t,paste_covers g h ?_ bx cy⟩
      intro P a u d f p
      exact w P a Q b' (c P (Finset.mem_filter.mpr ⟨a,u,d,f,p⟩))
    refine ⟨blank,fun _ _ _ q => Bool.noConfusion q,?_⟩
    intro P a u d f p
    exact (e ⟨P,Finset.mem_filter.mpr ⟨a,u,d,f,p⟩⟩).elim

end Feedback

#print axioms Feedback.puts
#print axioms Feedback.paste_allowed
#print axioms Feedback.paste_covers
#print axioms Feedback.fill
