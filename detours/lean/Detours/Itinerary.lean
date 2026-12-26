import Detours.ScaleChange

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Collection
open Waves Waves.Route Jump

variable {R : ℝ → ℝ} {t : ℕ → ℝ} {b c : ℝ}

def counts (t : ℕ → ℝ) (R : ℝ → ℝ) (n : ℕ) : ℕ :=
  ⌈(101/100)*R (depths t n)⌉₊

theorem Target.ordered_counts (H : Target R) (g : Grid t) : Monotone (counts t R) := by
  intro m n h
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (H.ordered (Real.exp_pos _) (Real.exp_pos _) (g.decreases.antitone h)) (by norm_num))

theorem Target.cap (H : Target R) (t : ℕ → ℝ) (n : ℕ) :
    (counts t R n:ℝ) ≤ 101/100*R (depths t n)+1 := by
  have hp := H.pos (show 0 < depths t n from Real.exp_pos _)
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 101/100*R (depths t n))).le

theorem Target.feasible (H : Target R) (h : fine t (logs R)) : slowCount (counts t R) := by
  intro c hc
  have hp : 0 < c/2 := by positivity
  have ht : Tendsto (fun n : ℕ => exp (c/2*n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hp)
  filter_upwards [small_values h hp,ht.eventually (eventually_ge_atTop 3)] with n hn he
  have hh : R (depths t n) ≤ exp (c/2*n) :=
    (Real.log_le_iff_le_exp (H.pos (Real.exp_pos _))).mp hn
  apply (H.cap t n).trans
  rw [show c*n = c/2*n+c/2*n by ring,Real.exp_add]
  nlinarith

theorem Target.factor (H : Target R) (h : fine t (logs R)) (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop, R (depths t (n+1)) ≤ b * R (depths t n) := by
  filter_upwards [h _ (Real.log_pos hb)] with n hn
  have hp := H.pos (show 0 < depths t (n+1) from Real.exp_pos _)
  have hq := H.pos (show 0 < depths t n from Real.exp_pos _)
  apply (Real.log_le_log_iff hp (mul_pos (zero_lt_one.trans hb) hq)).mp
  rw [Real.log_mul (zero_lt_one.trans hb).ne' hq.ne']
  exact sub_le_iff_le_add.mp hn

theorem Target.unbounded (H : Target R) (g : Grid t) (hr : Tendsto R (𝓝[>] 0) atTop) :
    Tendsto (counts t R) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro k
  filter_upwards [(hr.comp g.falls).eventually (eventually_ge_atTop (k:ℝ))] with n hn
  have hp := H.pos (show 0 < depths t n from Real.exp_pos _)
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact le_trans (by change (k:ℝ) ≤ R (depths t n) at hn;linarith :
    (k:ℝ) ≤ 101/100*R (depths t n)) (Nat.le_ceil _)

def delayed (k : ℕ) (F : Plan) (n : ℕ) := if n ≤ k then 0 else F n

theorem standby {F : Plan} (hm : Monotone F) (hs : slowCount F) (k : ℕ) :
    Monotone (delayed k F) ∧ slowCount (delayed k F) ∧
    Agree k (increments (delayed k F)) (fun _ => 0) ∧
    (Tendsto F atTop atTop → Tendsto (delayed k F) atTop atTop) := by
  have he : F =ᶠ[atTop] delayed k F := by
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [delayed,hn.not_ge]
  refine ⟨?_,?_,?_,fun ht => ht.congr' he⟩
  · intro i j hij
    unfold delayed
    split
    · exact Nat.zero_le _
    rw [if_neg (by omega)]
    exact hm hij
  · intro c hc
    filter_upwards [he,hs c hc] with n hn hh
    rwa [← hn]
  intro n hn
  simp [increments,Route.count,delayed,hn.le,show n+1 ≤ k by omega]

theorem zero_design : mountain (fun _ => 0) = Last.hill 0 := by
  have he : dial (frequency fun _ => 0) = fun _ => 0 := by
    ext; simp [dial,angle,frequency]
  rw [mountain,he]
  rfl

theorem Target.at_marks (H : Target R) (g : Grid t) (h : fine t (logs R)) (k : ℕ) :
    ∃ N : Plan, Ridge.Works (line N) ∧ Agree k N (fun _ => 0) ∧
      (Tendsto R (𝓝[>] 0) atTop → Last.alternatives (mountain N) 1) ∧
      ∀ᶠ n : ℕ in atTop, L (mountain N) (slack n) ∈
        Icc ((101/100*R (depths t n))/8) (271 + 606/100*R (depths t n)) := by
  obtain ⟨hm,hs,ha,ht⟩ := standby (H.ordered_counts g) (H.feasible h) k
  have hw := built (absorb hs)
  refine ⟨_,hw,ha,fun hr => Ridge.fixed_outcome hw (oscillating (ht (H.unbounded g hr))),?_⟩
  filter_upwards [eventually_ge_atTop 33,eventually_gt_atTop k] with n hn hk
  have he := sandwich (absorb hs) (by omega : 32 ≤ n)
  rw [budget hm le_rfl hn,budget hm (by norm_num) hn] at he
  rw [show delayed k (counts t R) n = counts t R n from if_neg hk.not_ge] at he
  refine ⟨le_trans (div_le_div_of_nonneg_right (Nat.le_ceil _) (by norm_num)) he.1,he.2.trans ?_⟩
  linarith [H.cap t n]

end Collection
end Detours
