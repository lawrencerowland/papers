import Certificate.Windows
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open Set TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
open MeasureTheory
open scoped ENNReal
namespace Route
namespace Bands

variable {F : Menu} {f h : Plane → ℝ} {N : Ruler} {x y : Pair} {shop : Shop}
variable {a b c d m q α L M R r : ℝ} {i j k t : ℕ}

def total (M R : ℝ) (k : ℕ) :=
  ∑ j ∈ Finset.range k, reach M R (j+1)

theorem telescope (M : ℝ) (hr : 0 < R) (k : ℕ) :
    (R-1)*total M R k = M - reach M R k := by
  induction k with
  | zero => simp [total,start]
  | succ k ih =>
    rw [total,Finset.sum_range_succ,mul_add,← total,ih]
    linarith [spacing M hr k]

theorem total_eq (M : ℝ) (hr : 1 < R) (k : ℕ) :
    total M R k = (M-M/R^k)/(R-1) :=
  (eq_div_iff (by linarith : R-1 ≠ 0)).mpr (by
    rw [mul_comm]; exact telescope M (by linarith) k)

theorem grid_exists (hm : 0 < m) (hM : m < M) (hr : 1 < R) :
    ∃ k : ℕ, m*R^k < M ∧ M ≤ m*R^(k+1) := by
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (M/m) hr
  have hb : ∃ j : ℕ, M ≤ m*R^j := ⟨u,((div_lt_iff₀' hm).mp hu).le⟩
  have hc := Nat.find_spec hb
  have he : Nat.find hb ≠ 0 := by
    intro h
    rw [h,pow_zero,mul_one] at hc
    exact (not_le.mpr hM) hc
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he
  rw [hk] at hc
  exact ⟨k,lt_of_not_ge (Nat.find_min hb (show k < Nat.find hb by omega)),hc⟩

theorem sweep_finite (B : ℝ → Set ℝ)
    (h : ∀ j < k, volume (B (reach M R (j+1))) ≠ ∞) :
    volume (sweep M R k B) ≠ ∞ :=
  (measure_biUnion_lt_top (μ:=volume) (f:=fun j => B (reach M R (j+1)))
    (Finset.range k).finite_toSet (fun j hj => (h j (Finset.mem_range.mp hj)).lt_top)).ne

theorem sweep_bound {B : ℝ → Set ℝ} (ha : 0 < M) (hr : 0 < R)
    (h : ∀ q > 0, volume.real (B q) ≤ a*q) :
    volume.real (sweep M R k B) ≤ a * total M R k := by
  apply (measureReal_biUnion_finset_le (μ:=volume) (Finset.range k)
    (fun j => B (reach M R (j+1)))).trans
  rw [total,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => h _ (reach_pos ha hr _))

theorem width_band (F : Menu) (ha : 0 < α) (hM : 0 < M) (hr : 0 < R) (k : ℕ) :
    volume (sweep M R k (band F α)) ≠ ∞ ∧
      volume.real (sweep M R k (band F α)) ≤ 2*α*total M R k := by
  refine ⟨sweep_finite _ (fun _ _ => by rw [band,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top),
    sweep_bound hM hr ?_⟩
  intro q hq
  rw [band,Real.volume_real_Ioc_of_le (by linarith [mul_pos ha hq])]
  linarith

/-- Include only budgets with a fallback known to be safe within M.
Here the observer may see the full table and return any member of it. -/
def impossible (F : Menu) (α M R : ℝ) :=
  {b | ready F b α M ∧ ¬∃ x, Robust F b α R x}

theorem finite_prices (hF : F.Finite) (hne : F.Nonempty) (K : ℝ) :
    ∃ shop, PricesUpTo F K shop := by
  have he (k w : ℝ) : ∃ x, Wins F (hinge k w) x := by
    obtain ⟨x,hx,hh⟩ := Set.exists_min_image F (cost (hinge k w)) hF hne
    exact ⟨x,hx,hh⟩
  choose shop hs using he
  exact ⟨shop,fun _ _ _ _ => hs _ _⟩

theorem finite_floor (hF : F.Finite) (hne : F.Nonempty) (b α K : ℝ) :
    ∃ L, Floor F b α K L := by
  obtain ⟨x,hx,hh⟩ := Set.exists_min_image F (optimistic b α K) hF hne
  exact ⟨_,x,hx,rfl,hh⟩

theorem cap_impossible (hF : F.Finite) (ha : 0 < α) (hM : 0 < M) (hr : 0 < R)
    (hm : ∀ x ∈ F, m ≤ x.1) (wide : M ≤ m*R^(k+1)) :
    volume (impossible F α M R) ≠ ∞ ∧
    volume.real (impossible F α M R) ≤ 2*α*total M R k := by
  obtain ⟨fin,cap⟩ := width_band F ha hM hr k
  have sub : impossible F α M R ⊆ sweep M R k (band F α) := by
    rintro b ⟨home,no⟩
    have hn : F.Nonempty := by obtain ⟨x,hx,_⟩ := home;exact ⟨x,hx⟩
    obtain ⟨shop,hs⟩ := finite_prices hF hn (1/α)
    obtain ⟨L,h⟩ := finite_floor hF hn b α (1/α)
    by_contra ho
    have hu : k < 2^k := Nat.lt_two_pow_self
    exact no ⟨_,(off_bands ha hs h hu hr hm wide home ho).2.robust⟩
  exact ⟨ne_top_of_le_ne_top fin (measure_mono sub),(measureReal_mono sub fin).trans cap⟩

end Bands
end Route
