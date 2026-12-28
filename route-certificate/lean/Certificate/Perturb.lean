import Certificate.Long
import Certificate.Genuine

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate

variable {ε x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


def shape (n : ℕ) := terrain n 1 - terrain n 0

theorem shape_smooth (n : ℕ) : ContDiff ℝ ∞ (shape n) :=
  (smooth_terrain n (by norm_num : (1:ℝ) ∈ Icc 0 1)).smooth.sub
    (smooth_terrain n (by norm_num : (0:ℝ) ∈ Icc 0 1)).smooth

theorem linear_change (n : ℕ) (ε : ℝ) :
    terrain n ε - terrain n 0 = ε • shape n := by
  ext p
  simp only [shape,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,terrain,Function.comp_apply,
    base,column,sill]
  ring

/-- The error relative to the fixed hill is a constant times one smooth
function. The following two estimates adapt the published Climb.Map proof. -/
theorem derivative_change {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f - g = ε • shape n) (j : ℕ) (p : Plane) :
    iteratedFDeriv ℝ j f p - iteratedFDeriv ℝ j g p = ε • iteratedFDeriv ℝ j (shape n) p := by
  have ha : ContDiffAt ℝ j f p := (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt
  have hb : ContDiffAt ℝ j (-g) p := (hg.neg.of_le (WithTop.coe_le_coe.mpr (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt
  have hc : ContDiffAt ℝ j (shape n) p := ((shape_smooth n).of_le (WithTop.coe_le_coe.mpr (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt
  rw [sub_eq_add_neg,← iteratedFDeriv_neg_apply,← iteratedFDeriv_add_apply ha hb,← sub_eq_add_neg,
    h,iteratedFDeriv_const_smul_apply hc]

theorem coefficients (n m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ j ≤ m, ∀ p ∈ frame,
    ‖iteratedFDeriv ℝ j (shape n) p‖ ≤ C := by
  have bound (j : ℕ) := frame_compact.exists_bound_of_continuousOn
    ((shape_smooth n).continuous_iteratedFDeriv (m := j)
      (WithTop.coe_le_coe.mpr (le_top : (j:ℕ∞) ≤ ⊤))).continuousOn
  induction m with
  | zero =>
    obtain ⟨D,hD⟩ := bound 0
    refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),?_⟩
    intro j hj p hp
    have he : j = 0 := by omega
    subst j
    exact (hD p hp).trans (le_max_right _ _)
  | succ m ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨D,hD⟩ := bound (m+1)
    refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
    intro j hj p hp
    rcases Nat.eq_or_lt_of_le hj with h|h
    · subst j;exact (hD p hp).trans (le_max_right _ _)
    exact (hc j (by omega) p hp).trans (le_max_left _ _)

theorem controlled (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ ε ≥ 0, ∀ N, Drift N (terrain n 0) (terrain n ε) (L*ε) := by
  obtain ⟨A,hA,ha⟩ := lip_on (smooth_terrain n (by norm_num : (0:ℝ) ∈ Icc 0 1))
  obtain ⟨B,hB,hb⟩ := lip_on (smooth_terrain n (by norm_num : (1:ℝ) ∈ Icc 0 1))
  refine ⟨A+B+1,by linarith,?_⟩
  intro ε hε N
  refine ⟨by positivity,?_⟩
  intro p hp q hq
  have hx (p : Plane) : terrain n ε p - terrain n 0 p = ε * (terrain n 1 p-terrain n 0 p) :=
    congrFun (linear_change n ε) p
  rw [hx,hx,← mul_sub,abs_mul,abs_of_nonneg hε]
  have h := abs_le.mp (ha p hp q hq)
  have h' := abs_le.mp (hb p hp q hq)
  have hl : |(terrain n 1 p-terrain n 0 p)-(terrain n 1 q-terrain n 0 q)| ≤
      (A+B+1)*dist p q :=
    abs_le.mpr ⟨by linarith [h.2,h'.1,dist_nonneg (x:=p) (y:=q)],
      by linarith [h.1,h'.2,dist_nonneg (x:=p) (y:=q)]⟩
  rw [mul_comm (A+B+1) ε,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl.trans
    (mul_le_mul_of_nonneg_left (step_dist N p q) (by linarith))) hε

/-- The same calibration works for all rulers and all errors up to one.
A prescribed finite number of derivatives can be controlled as well. -/
theorem calibration (n m : ℕ) :
    ∃ κ ∈ Ioc (0:ℝ) 1, ∀ α ∈ Ioc (0:ℝ) 1,
      κ*α ∈ Ioc (0:ℝ) 1 ∧
      (∀ N, Drift N (terrain n 0) (terrain n (κ*α)) (2*α)) ∧
      (∀ j ≤ m, ∀ p ∈ frame,
        ‖iteratedFDeriv ℝ j (terrain n (κ*α)) p - iteratedFDeriv ℝ j (terrain n 0) p‖ ≤ α) := by
  obtain ⟨C,hC,hc⟩ := coefficients n m
  obtain ⟨L,hL,hl⟩ := controlled n
  obtain ⟨κ,hκ,hu⟩ := exists_between (show 0 < min (1:ℝ) (min (1/C) (2/L)) from
    lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  obtain ⟨h1,hh⟩ := lt_min_iff.mp hu
  obtain ⟨h2,h3⟩ := lt_min_iff.mp hh
  refine ⟨κ,⟨hκ,h1.le⟩,?_⟩
  intro α ha
  have he : κ*α ∈ Ioc (0:ℝ) 1 :=
    ⟨mul_pos hκ ha.1,(mul_le_of_le_one_right hκ.le ha.2).trans h1.le⟩
  refine ⟨he,fun N => ⟨by linarith [ha.1],?_⟩,?_⟩
  · intro p hp q hq
    apply ((hl _ he.1.le N).2 _ hp _ hq).trans
    have hh := (lt_div_iff₀' hL).mp h3
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.le ha.1.le)
      ((abs_nonneg _).trans (N.horiz _ _))
  intro j hj p hp
  rw [derivative_change
    (smooth_terrain n (Ioc_subset_Icc_self he)).smooth
    (smooth_terrain n (by norm_num : (0:ℝ) ∈ Icc 0 1)).smooth
    (linear_change n (κ*α)) j p,norm_smul,Real.norm_eq_abs,abs_of_pos he.1]
  apply (mul_le_mul_of_nonneg_left (hc j hj p hp) he.1.le).trans
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ((lt_div_iff₀ hC).mp h2).le ha.1.le).trans_eq (one_mul _)

end Route.Gate
