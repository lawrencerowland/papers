import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §13. The two outer quarters, then the two outer eighths, and so on.
All distances here are heights in metres. -/
noncomputable section
open Set Filter Topology
namespace Paired

/-- The integer-power formulation of upper box dimension zero.
For each k, the k-th power of the interval count is O(1/r). -/
def BoxZero (S : Set ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∃ A : Finset ℝ, (A.card : ℝ)^k * r ≤ C ∧
      ∀ x ∈ S, ∃ a ∈ A, x ∈ Icc a (a+r)

theorem box_mono {S U : Set ℝ} (h : S ⊆ U) (hu : BoxZero U) : BoxZero S := by
  intro k
  obtain ⟨C,hC⟩ := hu k
  refine ⟨C, fun r hr h1 => ?_⟩
  obtain ⟨A,hA,hc⟩ := hC r hr h1
  exact ⟨A,hA,fun x hx => hc x (h hx)⟩

def digitWidth : ℕ → ℝ
  | 0 => 350
  | n+1 => digitWidth n / 2^(n+2)

theorem digit_pos (n : ℕ) : 0 < digitWidth n := by
  induction n with
  | zero => norm_num [digitWidth]
  | succ n ih => rw [digitWidth]; positivity

theorem digit_shrink (n : ℕ) : 4 * digitWidth (n+1) ≤ digitWidth n := by
  rw [digitWidth, ← mul_div_assoc, div_le_iff₀ (by positivity),mul_comm 4]
  exact mul_le_mul_of_nonneg_left (by
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 2 ≤ n+2 by omega)
    norm_num at h
    exact h) (digit_pos n).le

theorem digit_small : Tendsto digitWidth atTop (𝓝 0) := by
  have hi : ∀ n : ℕ, digitWidth n ≤ 350 * (1/4 : ℝ)^n := by
    intro n
    induction n with
    | zero => norm_num [digitWidth]
    | succ n ih => rw [pow_succ,← mul_assoc]; linarith [digit_shrink n]
  apply squeeze_zero (fun n => (digit_pos n).le) hi
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)).const_mul (350:ℝ)

def startDigit : ℕ → (ℕ → Bool) → ℝ
  | 0, _ => 360
  | n+1, b => startDigit n b + (if b n then digitWidth n - digitWidth (n+1) else 0)

theorem digit_continuous (n : ℕ) : Continuous (startDigit n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hg : Continuous (fun i : Bool => if i then digitWidth n - digitWidth (n+1) else 0) :=
      continuous_of_discreteTopology
    exact ih.add (hg.comp (continuous_apply n))

theorem digit_nest (b : ℕ → Bool) {n m : ℕ} (h : n ≤ m) :
    Icc (startDigit m b) (startDigit m b + digitWidth m) ⊆
      Icc (startDigit n b) (startDigit n b + digitWidth n) := by
  induction m, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih =>
    apply Subset.trans _ ih
    apply Icc_subset_Icc <;> rw [startDigit] <;> split <;>
      linarith [digit_pos (m+1),digit_shrink m]

def digitHeight (b : ℕ → Bool) := ⨆ n, startDigit n b

theorem digit_bounds (b : ℕ → Bool) (n : ℕ) :
    digitHeight b ∈ Icc (startDigit n b) (startDigit n b + digitWidth n) := by
  have h (n m : ℕ) : startDigit m b ≤ startDigit n b + digitWidth n := by
    rcases le_total n m with h|h
    · exact (digit_nest b h (left_mem_Icc.mpr (le_add_of_nonneg_right (digit_pos m).le))).2
    exact (digit_nest b h (right_mem_Icc.mpr (le_add_of_nonneg_right (digit_pos n).le))).1
  exact ⟨le_ciSup (show BddAbove (range (fun m => startDigit m b)) from
    ⟨_,forall_mem_range.mpr (h n)⟩) n, ciSup_le (h n)⟩

theorem digit_limit : TendstoUniformly startDigit digitHeight atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [digit_small.eventually (gt_mem_nhds he)] with n hn b
  have hb := digit_bounds b n
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hb.1)]
  exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr hb.2) hn

theorem digit_injective : Function.Injective digitHeight := by
  intro b c h
  have hs : ∀ n, startDigit n b = startDigit n c := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hb := digit_bounds b (n+1)
      have hc := digit_bounds c (n+1)
      rw [h,mem_Icc,startDigit,ih] at hb
      rw [mem_Icc,startDigit] at hc
      rw [startDigit,startDigit,ih]
      cases h₁ : b n <;> cases h₂ : c n <;>
        simp only [h₁,h₂,Bool.false_eq_true,if_false,if_true] at hb hc ⊢ <;>
        first | rfl | linarith [digit_pos (n+1),digit_shrink n]
  funext n
  have e := hs (n+1)
  rw [startDigit,startDigit,hs n] at e
  cases h₁ : b n <;> cases h₂ : c n <;>
    simp only [h₁,h₂,Bool.false_eq_true,if_false,if_true] at e ⊢ <;>
    first | rfl | linarith [digit_pos (n+1),digit_shrink n]

def digitSet := range digitHeight

theorem digit_compact : IsCompact digitSet :=
  isCompact_range (digit_limit.continuous (Eventually.of_forall digit_continuous))

theorem digit_uncountable : ¬ (digitSet.Countable) := by
  intro h
  have hc : (univ : Set (ℕ → Bool)).Countable := by
    simpa [digitSet] using h.preimage digit_injective
  obtain ⟨f,hf⟩ := hc.exists_eq_range univ_nonempty
  obtain ⟨n,hn⟩ : ∃ n, f n = fun i => !(f i i) := by
    change (fun i => !(f i i)) ∈ range f
    rw [← hf]; exact mem_univ _
  have he := congrFun hn n
  simp at he

theorem digit_intersection : digitSet =
    ⋂ n : ℕ, ⋃ b : ℕ → Bool, Icc (startDigit n b) (startDigit n b + digitWidth n) := by
  ext x
  simp only [mem_iInter,mem_iUnion]
  constructor
  · rintro ⟨b,rfl⟩ n
    exact ⟨b,digit_bounds _ _⟩
  intro h
  rw [← digit_compact.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε he
  obtain ⟨n,hn⟩ := (digit_small.eventually (gt_mem_nhds he)).exists
  obtain ⟨b,hb⟩ := h n
  refine ⟨digitHeight b,mem_range_self _,?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(digit_bounds b n).1,(digit_bounds b n).2,hb.1,hb.2]

theorem digit_formula (n : ℕ) : digitWidth n = 350 / 2^(n*(n+3)/2) := by
  induction n with
  | zero => norm_num [digitWidth]
  | succ n ih =>
    have h : (n+1)*(n+1+3) = n*(n+3) + 2*(n+2) := by ring
    rw [digitWidth,ih]
    rw [h,Nat.add_mul_div_left _ _ (by decide),pow_add]
    ring

theorem digit_cover (n : ℕ) :
    ∃ A : Finset ℝ, A.card ≤ 2^n ∧ ∀ b, startDigit n b ∈ A := by
  induction n with
  | zero => exact ⟨{360},by simp,by simp [startDigit]⟩
  | succ n ih =>
    obtain ⟨A,hA,hb⟩ := ih
    let B := A.image (fun a => a + (digitWidth n - digitWidth (n+1)))
    refine ⟨A ∪ B,?_,?_⟩
    · have hB : B.card ≤ 2^n := Finset.card_image_le.trans hA
      rw [pow_succ]
      exact (Finset.card_union_le _ _).trans (by omega)
    intro b
    rw [startDigit,Finset.mem_union]
    split
    · exact Or.inr (Finset.mem_image_of_mem _ (hb b))
    simpa only [add_zero] using Or.inl (b := startDigit n b ∈ B) (hb b)

theorem digit_decay (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, ((2:ℝ)^(n+1))^k * digitWidth n ≤ C := by
  let F (n : ℕ) := ((2:ℝ)^(n+1))^k * digitWidth n
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image (Finset.range (k+1)) F
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  refine ⟨F m,?_⟩
  intro n
  induction n with
  | zero => exact hm 0 (Finset.mem_range.mpr (by omega))
  | succ n ih =>
    by_cases h : n+1 ≤ k
    · exact hm (n+1) (Finset.mem_range.mpr (by omega))
    apply le_trans _ ih
    have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show k ≤ n+2 by omega)
    rw [digitWidth,pow_succ (2:ℝ) (n+1),mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left hp (digit_pos _).le

theorem digit_box : BoxZero digitSet := by
  intro k
  obtain ⟨C,hC⟩ := digit_decay k
  refine ⟨C,?_⟩
  intro r hr hr'
  have h : ∃ n, digitWidth n ≤ r :=
    (digit_small.eventually (ge_mem_nhds hr)).exists
  have hn := Nat.find_spec h
  obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find h ≠ 0 by
    intro e
    rw [e,digitWidth] at hn
    linarith)
  have hnr := lt_of_not_ge (Nat.find_min h (show n < Nat.find h by omega))
  rw [hn'] at hn
  obtain ⟨A,hA,hb⟩ := digit_cover (n+1)
  refine ⟨A,le_trans ?_ (hC n),?_⟩
  · have hA' : (A.card : ℝ) ≤ 2^(n+1) := by exact_mod_cast hA
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hA' _) hnr.le hr.le (by positivity)
  rintro _ ⟨b,rfl⟩
  exact ⟨_,hb b,Icc_subset_Icc le_rfl (add_le_add_left hn _) (digit_bounds b (n+1))⟩

theorem digit_range : digitSet ⊆ Icc (360:ℝ) 710 := by
  rintro _ ⟨b,rfl⟩
  have h := digit_bounds b 0
  norm_num [startDigit,digitWidth] at h
  exact h

end Paired
