import Samples
import Sliding
open Function Set
open scoped BigOperators Classical
noncomputable section
namespace FiniteSums
variable {I J K X Y : Type} [Fintype I] [Fintype J] [Fintype K]
variable [AddCommMonoid X] [AddCommMonoid Y]
variable {P Q : X → Prop} {r m n k : ℕ} {A B : Set ℕ} {δ ε : ℝ}
open Filter
variable {g : Vec r → ℝ}

/- Boundary loss for a fixed translation of a box. -/
theorem slide_vec [NeZero n] (a : ∀ x, 0 ≤ g x) (h : ∀ x, g x ≤ 1)
    (v : Vec r) :
    mean (fun x : Sample r n => g (shift 0 x)) ≤
      mean (fun x : Sample r n => g (v + shift 0 x)) +
        ((∑ i, v i : ℕ) : ℝ) / n := by
  induction r with
  | zero =>
    have e : v = 0 := Subsingleton.elim _ _
    rw [e]
    simp only [zero_add,Pi.zero_apply,Finset.sum_const_zero,Nat.cast_zero,zero_div,add_zero,le_refl]
  | succ r ih =>
    rw [← complete v]
    have z : (0 : Vec (r+1)) = put 0 0 := by
      simpa only [Pi.zero_apply,show rest (0 : Vec (r+1)) = 0 from rfl] using
        (complete (0 : Vec (r+1))).symm
    rw [mean_cons,mean_cons,z]
    have plus (v w : Vec r) (t b : ℕ) : put t v + put b w = put (t+b) (v+w) := by
      funext j
      cases j using Fin.cases <;> simp only [Pi.add_apply,first,later]
    simp only [shift_cons,zero_add,plus,Fin.sum_univ_succ,first,later,Nat.cast_add,add_div]
    let f := fun y : Vec r => mean (fun j : Fin n => g (put j.val y))
    have k := ih (g:=f) (fun _ => mean_nonneg fun _ => a _)
      (fun _ => mean_le fun _ => h _) (rest v)
    let g' := fun y : Vec r => mean (fun j : Fin n => g (put (v 0 + j.val) y))
    have t : ∀ y, f y ≤ g' y + (v 0 : ℝ)/n :=
      fun y => slide_loss (g:=fun l => g (put l y)) (fun _ => a _) (fun _ => h _) _ _
    have u := mean_mono fun x : Sample r n => t (rest v + shift 0 x)
    rw [mean_add,mean_const] at u
    exact k.trans ((add_le_add_right u _).trans_eq (add_assoc _ _ _))

theorem often_box {D : Vec r → Prop} : often D ↔ large D := by
  constructor
  · rintro ⟨δ,h,v⟩
    refine ⟨_,h,fun M => ?_⟩
    obtain ⟨b,t⟩ := v (Sample r (M+1)) (shift 0)
    refine ⟨M+1,Nat.lt_succ_self _,b,?_⟩
    have e : ∀ x : Sample r (M+1), b + shift 0 x = shift b x :=
      fun x => funext (fun i => by simp [shift])
    simpa only [e,fraction] using t
  rintro ⟨δ,h,p⟩
  refine ⟨δ/2,half_pos h,?_⟩
  intro I _ _ u
  let L := Finset.univ.sup (fun i => ∑ j, u i j)
  obtain ⟨M,t⟩ := eventually_atTop.mp (slide_small L (half_pos h))
  obtain ⟨n,q,v,b⟩ := p M
  obtain ⟨nn,e⟩ := t n q.le
  letI : NeZero n := ⟨nn.ne'⟩
  let g := fun x => bit (D (v+x))
  have d : δ ≤ mean (fun x : Sample r n => g (shift 0 x)) := by
    have f : ∀ x : Sample r n, v + shift 0 x = shift v x :=
      fun x => funext (fun i => by simp [shift])
    simpa only [f,g,fraction] using b
  have w : δ/2 ≤ mean (fun x : Sample r n => mean (fun i => bit (D (v + shift 0 x + u i)))) := by
    rw [mean_switch]
    apply le_mean
    intro i
    have r' : ∑ j, u i j ≤ L := Finset.le_sup (f:=fun i => ∑ j, u i j) (Finset.mem_univ i)
    have m := (div_le_div_of_nonneg_right
      (show ((∑ j, u i j : ℕ) : ℝ) ≤ L by exact_mod_cast r') (Nat.cast_nonneg (α:=ℝ) n)).trans e
    have r0 := d.trans (slide_vec (n:=n) (g:=g) (fun _ => bit_nonneg _) (fun _ => bit_le _) (u i))
    have ea : ∀ x : Sample r n, bit (D (v + shift 0 x + u i)) = g (u i + shift 0 x) :=
      fun x => by simp only [g,add_assoc,add_comm (u i)]
    simp only [ea]
    linarith
  obtain ⟨x,y⟩ := attained (fun x : Sample r n => mean (fun i => bit (D (v + shift 0 x + u i))))
  exact ⟨_,w.trans y⟩


end FiniteSums

#print axioms FiniteSums.slide_vec
#print axioms FiniteSums.often_box
