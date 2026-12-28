import Projection
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {A B D C : Set ℕ} {a b c u v ε δ : ℝ}
open scoped Classical
open Filter
variable {P Q : Vec r → Prop} {y z : Vec r} {e : Pick r}

theorem thin_weaken (p : thin Q) (u : ∀ y, P y → Q y) : thin P := by
  intro δ h
  filter_upwards [p δ h] with L s y
  exact (mean_mono (fun _ => bit_mono (u _))).trans (s y)

theorem thin_union [Nonempty ι] (p : ι → Vec r → Prop)
    (s : ∀ i, thin (p i)) : thin (fun y => ∃ i, p i y) := by
  intro δ hp
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let v : ℝ := δ / Fintype.card ι
  have d : 0 < v := div_pos hp hc
  have ev : ∀ᶠ L in atTop, ∀ i, ∀ y, fraction (p i) y L ≤ v :=
    eventually_all.mpr fun i => s i v d
  filter_upwards [ev] with L t y
  have e : ∀ x, bit (∃ i, p i x) ≤ ∑ i, bit (p i x) := by
    intro x
    by_cases b : ∃ i, p i x
    · obtain ⟨i,a⟩ := b
      rw [yes (show ∃ j, p j x from ⟨i,a⟩),←yes a]
      exact Finset.single_le_sum (f:=fun j => bit (p j x)) (fun j _ => bit_nonneg (p j x)) (Finset.mem_univ i)
    rw [no b]
    exact Finset.sum_nonneg (fun _ _ => bit_nonneg _)
  refine (mean_mono (fun x : Sample r L => e (shift y x))).trans ?_
  rw [mean_sum]
  refine (Finset.sum_le_sum (fun i _ => t i y)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,v]
  exact le_of_eq (mul_div_cancel₀ δ hc.ne')

theorem avoiding (h : large P) (s : thin Q) : large (fun y => P y ∧ ¬Q y) := by
  obtain ⟨δ,p,h⟩ := h
  have d : 0 < δ/2 := half_pos p
  obtain ⟨m,b⟩ := eventually_atTop.mp (s _ d)
  refine ⟨_,d,fun M => ?_⟩
  obtain ⟨L,l,y,t⟩ := h (max M m)
  refine ⟨L,by omega,y,?_⟩
  have k : ∀ x, bit (P x) - bit (Q x) ≤ bit (P x ∧ ¬Q x) := by
    intro x
    by_cases a : Q x
    · rw [yes a]
      exact (sub_nonpos.mpr (bit_le _)).trans (bit_nonneg _)
    rw [no a,sub_zero]
    exact bit_mono (fun v => ⟨v,a⟩)
  have w : δ / 2 ≤ fraction P y L - fraction Q y L := by
    linarith only [t,b L (by omega) y]
  unfold fraction at w
  rw [←mean_sub] at w
  exact w.trans (mean_mono fun _ => k _)

theorem separating (h : large P) : large (fun y => P y ∧ Injective (total y)) := by
  let b (t : Pick r × Pick r) (y : Vec r) := t.1 ≠ t.2 ∧ total y t.1 = total y t.2
  apply weaker (avoiding h (thin_union b (fun i => tiny_clash i.1 i.2)))
  rintro y ⟨p,n⟩
  exact ⟨p,fun i j w => Classical.byContradiction fun u => n ⟨(i,j),u,w⟩⟩

theorem discard (h : systems A r) (s : ¬plentiful B) : systems (A \ B) r := by
  let q (e : Pick r) (y : Vec r) := e ≠ empty r ∧ total y e ∈ B
  apply weaker (avoiding h (thin_union q (small_shadow s)))
  rintro y ⟨w,t⟩ e u
  exact ⟨w e u,fun a => t ⟨e,u,a⟩⟩

/- The hitting condition is restricted to positive tuples even though
   the density definitions use origins starting at zero. -/
def hits (C : Set ℕ) (r : ℕ) :=
  ∀ y : Vec r, Injective (total y) →
    ∃ e, e ≠ empty r ∧ total y e ∈ C

theorem positive_total (j : Injective (total y)) (n : e ≠ empty r) :
    0 < total y e := Nat.pos_of_ne_zero fun b => n (j (b.trans (empty_total _).symm))

theorem dense_hit (p : systems A r) (h : hits C r) : plentiful (A ∩ C) := by
  by_contra s
  obtain ⟨y,w,j⟩ := large_has (separating (discard p s))
  obtain ⟨e,b,u⟩ := h y j
  exact (w e b).2 ⟨(w e b).1,u⟩

end FiniteSums

#print axioms FiniteSums.thin_weaken
#print axioms FiniteSums.thin_union
#print axioms FiniteSums.avoiding
#print axioms FiniteSums.separating
#print axioms FiniteSums.discard
#print axioms FiniteSums.positive_total
#print axioms FiniteSums.dense_hit
