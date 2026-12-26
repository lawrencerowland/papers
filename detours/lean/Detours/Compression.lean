import Detours.Gaps
import Detours.StepWidths

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

variable {t x y : ℕ → ℝ} {r : ℝ} {A n : ℕ}

def insert_start (d : ℕ → ℝ) (r : ℝ) (A : ℕ) (n : ℕ) :=
  if n = 0 then 400-r else 400-d (n+A)

def depths (t : ℕ → ℝ) (n : ℕ) := exp (-t n)

theorem Grid.falls (G : Grid t) : Tendsto (depths t) atTop (𝓝[>] 0) :=
  falling.comp G.large

theorem Grid.decreases (G : Grid t) : StrictAnti (depths t) :=
  fun _ _ h => Real.exp_lt_exp.mpr (neg_lt_neg (G.rise h))

theorem insert_levels {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝[>] 0)) (hp : ∀ k > 0, 0 < d k)
    (h : ∀ k > 0, d (k+1) < d k) (hr : 0 < r) (ha : d (1+A) < r) :
    Levels (insert_start d r A) := by
  refine ⟨strictMono_nat_of_lt_succ ?_,?_,?_⟩
  · rintro (_|n)
    · simpa only [insert_start,if_pos rfl,if_neg one_ne_zero] using sub_lt_sub_left ha 400
    simp only [insert_start,if_neg (Nat.succ_ne_zero _),Nat.succ_add]
    exact sub_lt_sub_left (h _ (Nat.succ_pos _)) _
  · intro n
    unfold insert_start
    split
    · exact sub_lt_self _ hr
    exact sub_lt_self _ (hp _ (by omega))
  have ht := (tendsto_nhdsWithin_iff.mp hd).1.comp (tendsto_add_atTop_nat A)
  have hu := tendsto_const_nhds (x:=(400:ℝ)) |>.sub ht
  rw [sub_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [insert_start,hn.ne']

theorem x_width (hn : 0 < n) (hx : x = insert_start slack r A) :
    exp (-8*((n+A:ℕ):ℝ)) ≤ x (n+1)-x n := by
  rw [hx,insert_start,insert_start,if_neg (by omega),if_neg hn.ne',
    show n+1+A = n+A+1 by omega,sub_sub_sub_cancel_left]
  exact gap_exp (by omega)

theorem y_width (hn : 0 < n) (hy : y = insert_start (depths t) r A) :
    y (n+1)-y n ≤ exp (-t (n+A)) := by
  rw [hy,insert_start,insert_start,if_neg (by omega),if_neg hn.ne',
    sub_sub_sub_cancel_left]
  exact sub_le_self _ (Real.exp_pos _).le

theorem decay {z w : ℝ} {i m : ℕ} (hn : n ≤ m)
    (h : exp (-8*m) ≤ z) (hu : (8*i+1:ℝ)*m ≤ w) :
    exp (-w)*(z⁻¹^i+1) ≤ 2*exp (-1)^n := by
  have hi := pow_le_pow_left₀ (inv_nonneg.mpr ((Real.exp_pos _).le.trans h))
    (inv_anti₀ (Real.exp_pos _) h) i
  rw [← Real.exp_neg,← Real.exp_nat_mul] at hi
  have hb : 1 ≤ exp ((i:ℝ)* -(-8*m)) := by
    rw [Real.one_le_exp_iff]
    have : 0 ≤ -(-8*(m:ℝ)) := by linarith
    positivity
  rw [← Real.exp_nat_mul]
  calc
    _ ≤ exp (-w)*(2*exp ((i:ℝ)* -(-8*m))) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = 2*exp (-w+(i:ℝ)* -(-8*m)) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
      rw [Real.exp_le_exp]
      linarith [Nat.cast_le (α:=ℝ) |>.mpr hn]

theorem compress (G : Grid t) (hx : Levels x) (hy : Levels y)
    (hx' : x = insert_start slack r A) (hy' : y = insert_start (depths t) r A) :
    ContDiff ℝ ∞ (series x y) := by
  choose C hC h using part_size hx
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (show (-1:ℝ) < 0 by norm_num))
  apply contDiff_tsum_of_eventually (f:=fun n => (y (n+1)-y n) • part x n)
    (v:=fun i n => 2 * exp (-1)^n * C i) (fun n => (part_smooth x n).const_smul (y (n+1)-y n))
    (fun i _ => (hs.mul_left 2).mul_right (C i))
  intro i _
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0,(tendsto_add_atTop_nat A).eventually
    (G.fast (8*i+1))] with n hn he
  intro s
  have hp := (sub_pos.mpr (hy.next n)).le
  rw [iteratedFDeriv_const_smul_apply (a:=y (n+1)-y n) (i:=i) (x:=s)
    ((part_smooth x n).contDiffAt.of_le (mod_cast le_top)),norm_smul,Real.norm_of_nonneg hp]
  apply (mul_le_mul (y_width hn hy') (h i n s) (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (decay (Nat.le_add_right _ _) (x_width hn hx') he)
    (le_trans zero_le_one (hC i))

end Collection
end Detours
