import BoxDensities
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {A B D C : Set ℕ} {a b c u v ε δ : ℝ}
open scoped Classical
open Filter
variable {y : Vec r} {e : Pick r}

/- A nonempty subsum has the distribution of a translated interval
   conditional on the other coordinates. -/
theorem shadow [NeZero L] (p : ∀ b, freq B b L ≤ δ) (ne : e ≠ empty r) :
    mean (fun x : Sample r L => bit (total (shift y x) e ∈ B)) ≤ δ := by
  induction r with
  | zero => exact False.elim (ne (funext (fun i => Fin.elim0 i)))
  | succ r ih =>
    rw [← complete e] at ne ⊢
    rw [← complete y,mean_cons]
    simp only [shift_cons, first_total]
    cases v : e 0 with
    | false =>
      simp only [Bool.false_eq_true,if_false,zero_add,mean_const]
      apply ih
      intro b
      apply ne
      rw [v,b,empty_cons]
    | true =>
      apply mean_le
      intro t
      simp only [if_true]
      have k := p (y 0 + total (shift (rest y) t) (rest e))
      unfold freq at k
      convert k using 1
      apply mean_congr
      intro i
      rw [Nat.add_right_comm]

theorem one_hit [NeZero L] (p : Fin L → Prop)
    (u : ∀ i j, p i → p j → i = j) :
    mean (fun i => bit (p i)) ≤ 1 / (L : ℝ) := by
  unfold mean
  rw [Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases v : ∃ i, p i
  · obtain ⟨i,q⟩ := v
    rw [Finset.sum_eq_single i]
    · exact (yes q).le
    · exact fun j _ h => no (fun w => h (u j i w q))
    · simp
  push_neg at v
  simp [fun i => no (v i)]

theorem clash [NeZero L] {f : Pick r} (h : e ≠ f) :
    mean (fun x : Sample r L => bit (total (shift y x) e =
      total (shift y x) f)) ≤ 1 / (L : ℝ) := by
  induction r with
  | zero => exact False.elim (h (funext (fun i => Fin.elim0 i)))
  | succ r ih =>
    rw [← complete e,← complete f] at h ⊢
    rw [← complete y,mean_cons]
    simp only [shift_cons,first_total]
    by_cases z : e 0 = f 0
    · simp only [z,add_right_inj,mean_const]
      apply ih
      exact fun w => h (by rw [z,w])
    apply mean_le
    intro x
    apply one_hit
    intro i j hi hj
    apply Fin.ext
    cases v : e 0 <;> cases w : f 0 <;> simp [v,w] at hi hj z <;> omega

/- A predicate is negligible on boxes when it has upper Banach density zero. -/
def thin (P : Vec r → Prop) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ L in atTop, ∀ y, fraction P y L ≤ δ

theorem small_shadow (s : ¬plentiful B) (e : Pick r) :
    thin (fun y => e ≠ empty r ∧ total y e ∈ B) := by
  intro δ p
  obtain ⟨M,u⟩ := small s p
  filter_upwards [eventually_gt_atTop M] with L l y
  letI : NeZero L := ⟨by omega⟩
  by_cases ne : e = empty r
  · simp only [fraction,ne,ne_eq,not_true_eq_false,false_and,no (not_false),
      mean_const,p.le]
  refine le_trans (mean_mono (fun x => bit_mono (fun a => a.2))) ?_
  exact shadow (fun b => (u L l b).le) ne

theorem tiny_clash (e f : Pick r) :
    thin (fun y => e ≠ f ∧ total y e = total y f) := by
  intro δ p
  obtain ⟨M,u⟩ := exists_nat_gt (1/δ)
  filter_upwards [eventually_gt_atTop M] with L l y
  letI : NeZero L := ⟨by omega⟩
  by_cases ne : e = f
  · simp only [fraction,ne,ne_eq,not_true_eq_false,false_and,no (not_false),
      mean_const,p.le]
  have lt : 1/δ < (L:ℝ) := u.trans (by exact_mod_cast l)
  refine le_trans (mean_mono (fun x => bit_mono (fun a => a.2))) ?_
  exact (clash ne).trans ((div_lt_iff' (by exact_mod_cast (show 0 < L by omega) : (0:ℝ) < L)).mpr
    ((div_lt_iff p).mp lt)).le

end FiniteSums

#print axioms FiniteSums.shadow
#print axioms FiniteSums.one_hit
#print axioms FiniteSums.clash
#print axioms FiniteSums.small_shadow
#print axioms FiniteSums.tiny_clash
