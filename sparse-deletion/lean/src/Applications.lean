import Seed
import Together
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {C D : Set ℕ} {a b c u v ε δ : ℝ}
open scoped Classical
variable {A B U : Set ℕ+} {G : Tests}

theorem sample_cover (p : Feedback.piecewise A) : plentiful (natural A) := by
  obtain ⟨k,h⟩ := p
  have t : 0 < k := by
    obtain ⟨s,d⟩ := h 1
    obtain ⟨i,_,u,v⟩ := d s le_rfl (by omega)
    omega
  have q : (0:ℝ) < k := by exact_mod_cast t
  letI : NeZero k := ⟨t.ne'⟩
  refine ⟨1/(k:ℝ),by positivity,fun M => ?_⟩
  let L := M+1
  obtain ⟨s,d⟩ := h L
  let b := fun (j : Fin L) (r : Fin k) => bit (s+r.val+j.val ∈ natural A)
  have e : ∀ j : Fin L, 1/(k:ℝ) ≤ mean (b j) := by
    intro j
    have := j.isLt
    obtain ⟨i,a,m,n⟩ := d (s+j.val) (by omega) (by omega)
    let r : Fin k := ⟨i.val-(s+j.val),by omega⟩
    have o : s+r.val+j.val ∈ natural A := ⟨i,a,by dsimp only [r];omega⟩
    unfold mean
    rw [Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ q.le
    exact le_trans (show 1 ≤ b j r from (yes o).ge)
      (Finset.single_le_sum (f:=b j) (fun _ _ => bit_nonneg _) (Finset.mem_univ r))
  have f := le_mean e
  rw [mean_switch b] at f
  obtain ⟨r,a⟩ := attained (fun r => mean (fun j => b j r))
  exact ⟨L,Nat.lt_succ_self M,s+r.val,f.trans a⟩

def compatible (G : Tests) := ∀ r, ∀ D ∈ G r, accompanied D

theorem intersection_test (u : compatible G) (p : A ∈ Feedback.dcPS) (r : ℕ) :
    rich G r (natural A) := by
  intro D d
  have v := sample_cover (Feedback.stretches (retains p (u r D d)))
  apply enlarge v
  rintro _ ⟨i,⟨h,w⟩,rfl⟩
  exact ⟨⟨i,h,rfl⟩,w⟩

/- The stronger conclusion of positive tuple density, for
   all non-empty lengths and with all sums different. -/
theorem many_in_dcPS (s : Tower G) (u : compatible G) (p : A ∈ Feedback.dcPS)
    (r : ℕ) :
    large (fun y : Vec (r+1) => fs (natural A) y ∧ Injective (total y)) :=
  many_distinct s (intersection_test u p r)

def IPzero (A : Set ℕ+) := ∀ r : ℕ, ∃ y : Vec (r+1), fs (natural A) y
def dualIP := Feedback.dual {A | IPzero A}

theorem question_7_5 (s : Tower G) (u : compatible G) (p : A ∈ Feedback.dcPS) :
    IPzero A := by
  intro r
  obtain ⟨y,h,_⟩ := large_has (many_in_dcPS s u p r)
  exact ⟨y,h⟩

theorem dual_inclusion (s : Tower G) (u : compatible G) :
    dualIP ⊆ Feedback.preserves Feedback.dcS := by
  rw [←Feedback.dual_crossed dcS_up,←Feedback.identify]
  exact fun _ h _ p => h _ (question_7_5 s u p)

theorem dcS_all : (univ : Set ℕ+) ∈ Feedback.dcS := by
  apply Feedback.realisation
  intro E _ _
  refine ⟨2,fun n => ?_⟩
  exact ⟨⟨n+1,Nat.succ_pos n⟩,⟨mem_univ _,fun _ _ => mem_univ _⟩,
    Nat.le_succ n,Nat.lt_succ_self (n+1)⟩

theorem question_6_7 (s : Tower G) (u : compatible G) : dualIP ⊆ Feedback.dcS := by
  intro A h
  simpa only [inter_univ] using dual_inclusion s u h univ dcS_all

end FiniteSums

#print axioms FiniteSums.sample_cover
#print axioms FiniteSums.intersection_test
#print axioms FiniteSums.many_in_dcPS
#print axioms FiniteSums.question_7_5
#print axioms FiniteSums.dual_inclusion
#print axioms FiniteSums.dcS_all
#print axioms FiniteSums.question_6_7
