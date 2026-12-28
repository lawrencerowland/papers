import Differences
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {A B D C : Set ℕ} {a b c u v ε δ : ℝ}
open scoped Classical
open Filter
variable {f g : ℕ → ℝ} {t : ℝ}

def close (a b ε : ℝ) := ∃ m : ℤ, |a-b-(m:ℝ)| < ε
def arc (f : ℕ → ℝ) (b ε : ℝ) := {n | close (f n) b ε}

theorem close.difference (p : close u a ε) (q : close v b δ) :
    close (u-v) (a-b) (ε+δ) := by
  obtain ⟨i,h⟩ := p
  obtain ⟨j,k⟩ := q
  refine ⟨i-j,?_⟩
  rw [Int.cast_sub,abs_lt]
  rw [abs_lt] at h k
  constructor <;> linarith only [h.1,h.2,k.1,k.2]

theorem two_faces {y : Vec r} (w : fs A (put h y)) :
    fs A y ∧ ∀ e, h + total y e ∈ A := (fs_more h y).mp w

/- Taking one difference removes the common phase and doubles the
   admissible error on the nonempty sums of the other directions. -/
theorem lower_dimension {y : Vec r} (w : fs (arc f b ε) (put h y)) :
    fs (arc (change f h) 0 (ε+ε)) y := by
  obtain ⟨u,v⟩ := two_faces w
  intro e p
  have j : close (f (h+total y e)) b ε := v e
  have z : close (f (total y e)) b ε := u e p
  simpa only [sub_self] using j.difference z

theorem empty_constraint (d : degree r f) {y : Vec (r+1)} (p : fs (arc f b ε) y) :
    close (f 0) b ((2^(r+1)-1)*ε) := by
  induction r generalizing f b ε with
  | zero =>
    have a : close (f (y 0)) b ε := one_sum.mp p
    rw [d (y 0)] at a
    norm_num
    exact a
  | succ r ih =>
    rw [←complete y] at p
    let h := y 0
    have v : close (f (h+total (rest y) (empty _))) b ε := (two_faces p).2 _
    rw [empty_total, Nat.add_zero] at v
    have k := ih (d h) (lower_dimension p)
    have w := v.difference k
    rw [change,Nat.add_zero,sub_sub_cancel,sub_zero] at w
    convert w using 1
    ring

theorem half_missed (p : a ≤ 1/2) : ¬close 0 (1/2) a := by
  rintro ⟨m,h⟩
  rw [abs_lt] at h
  rcases le_or_gt 0 m with j|j
  · have u : (0:ℝ) ≤ (m:ℝ) := by exact_mod_cast j
    linarith only [u,h.1,p]
  have u : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
  linarith only [u,h.2,p]

theorem no_cube (h : 0 < r) (t : ℝ)
    (z : (2^(r+1)-1)*ε ≤ 1/2) (y : Vec (r+1)) :
    ¬fs (arc (fun n => t * (n:ℝ)^r) (1/2) ε) y := by
  intro p
  have e := empty_constraint (monomial t r) p
  rw [Nat.cast_zero,zero_pow h.ne',mul_zero] at e
  exact half_missed z e

end FiniteSums

#print axioms FiniteSums.close.difference
#print axioms FiniteSums.two_faces
#print axioms FiniteSums.lower_dimension
#print axioms FiniteSums.empty_constraint
#print axioms FiniteSums.half_missed
#print axioms FiniteSums.no_cube
