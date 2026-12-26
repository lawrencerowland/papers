import Detours.Marks

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

/-- Rates may be irregular and need only satisfy the limit at zero. -/
def Subpower (R : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → Tendsto (fun δ : ℝ => δ^p * R δ) (𝓝[>] 0) (𝓝 0)

def window (n : ℕ) := Icc (exp (-16*((n:ℝ)+1))) (exp (-16*n))
def asks (R : ℝ → ℝ) (n : ℕ) := (fun x => |R x|) '' window n
def demand (R : ℝ → ℝ) (n : ℕ) := sSup (asks R n)
def schedule (R : ℝ → ℝ) (n : ℕ) : ℕ := ⌊(n:ℝ)*(1+demand R n)⌋₊ + 1

variable {R : ℝ → ℝ} {n : ℕ} {δ q : ℝ}

theorem right_in (n : ℕ) : exp (-16*n) ∈ window n :=
  ⟨Real.exp_le_exp.mpr (by linarith),le_rfl⟩

theorem enough (R : ℝ → ℝ) (n : ℕ) : 1 ≤ schedule R n := Nat.succ_pos _

theorem labels : Tendsto (fun n : ℕ => exp (-16*n)) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall (fun _ => Real.exp_pos _)⟩
  simpa only [Function.comp_apply,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < (16:ℝ) by norm_num))

theorem log_bound (hR : Subpower R) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ δ ∈ window n, |R δ| ≤ exp (q*n) := by
  let p := q/32
  have hp : 0 < p := by unfold p;positivity
  have hh : ∀ᶠ δ : ℝ in 𝓝[>] 0, |δ^p * R δ| < 1 :=
    (hR p hp).abs.eventually (eventually_lt_nhds (by norm_num))
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  filter_upwards [eventually_ge_atTop 1,
    labels.eventually (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha))] with n hn ht
  intro δ hd
  have hd' := (Real.exp_pos _).trans_le hd.1
  have he : |δ^p * R δ| < 1 := h ⟨hd',hd.2.trans_lt ht⟩
  rw [abs_mul,abs_of_pos (by positivity : 0 < δ^p),mul_comm] at he
  have hh' : exp (-16*((n:ℝ)+1))^p ≤ δ^p :=
    Real.rpow_le_rpow (Real.exp_pos _).le hd.1 hp.le
  apply le_trans ((lt_div_iff₀ (by positivity : 0 < δ^p)).mpr he).le
  apply (one_div_le_one_div_of_le (by positivity) hh').trans
  rw [← Real.exp_mul,one_div,← Real.exp_neg,Real.exp_le_exp]
  unfold p
  nlinarith [show 1 ≤ (n:ℝ) by exact_mod_cast hn]

theorem sized (hR : Subpower R) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ demand R n ∧ demand R n ≤ exp (q*n) ∧
      ∀ δ ∈ window n, |R δ| ≤ demand R n := by
  filter_upwards [log_bound hR hq] with n hn
  have hh : ∀ z ∈ asks R n, z ≤ exp (q*n) := by
    rintro _ ⟨t,ht,rfl⟩;exact hn _ ht
  have ht (δ : ℝ) (hd : δ ∈ window n) : |R δ| ≤ demand R n :=
    le_csSup ⟨_,hh⟩ ⟨δ,hd,rfl⟩
  exact ⟨(abs_nonneg _).trans (ht _ (right_in n)),
    csSup_le ⟨_,_,right_in n,rfl⟩ hh,ht⟩

theorem linear_price (C : ℝ) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, C*n ≤ exp (q*n) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*C/q^2))] with n hn
  have hv := (div_le_iff₀ (by positivity : 0 < q^2)).mp hn
  have hl := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  have hh : q*n/2 ≤ exp (q*n/2) := by linarith [Real.add_one_le_exp (q*n/2)]
  have hz := pow_le_pow_left₀ (show 0 ≤ q*n/2 by positivity) hh 2
  rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(q*n/2) = q*n by push_cast;ring] at hz
  nlinarith

end Waves
end Detours
