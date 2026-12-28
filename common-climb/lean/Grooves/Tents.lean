import Grooves.Array
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

def tents (n : ℕ) (e h x : ℝ) := h * (series n e (n*x) + series n e (-(n*x)))

variable {n : ℕ} {e h c d η δ x : ℝ}

@[fun_prop] theorem tents_smooth (n : ℕ) (e h : ℝ) : ContDiff ℝ ∞ (tents n e h) := by
  unfold tents
  fun_prop

theorem tents_even (n : ℕ) (e h x : ℝ) : tents n e h (-x) = tents n e h x := by
  simp only [tents,mul_neg,neg_neg,add_comm]

theorem tents_eq (he : 0 < e) (n : ℕ) (h x : ℝ) :
    tents n e h x = h * series n e (n*|x|) := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,tents,series_out he (Or.inl (neg_nonpos.mpr
      (mul_nonneg (Nat.cast_nonneg n) hx))),add_zero]
  rw [abs_of_nonpos hx,tents,series_out he (Or.inl
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hx)),zero_add,mul_neg]

theorem tents_zero (he : 0 < e) (n : ℕ) (h : ℝ) (hx : 1 ≤ |x|) :
    tents n e h x = 0 := by
  rw [tents_eq he,series_out he (Or.inr (le_mul_of_one_le_right (Nat.cast_nonneg n) hx)),mul_zero]

theorem tents_quiet (he : 0 < e) (n : ℕ) (h : ℝ) :
    ∀ᶠ x in 𝓝 (0:ℝ), tents n e h x = 0 := by
  have hc : Continuous fun t : ℝ => 2*(1+e)*(n*|t|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (show 2*(1+e)*(n*|(0:ℝ)|) < e by simpa))] with t ht
  rw [tents_eq he]
  suffices h0 : series n e (n*|t|) = 0 by rw [h0,mul_zero]
  apply Finset.sum_eq_zero
  intro i hi
  apply bump_left he
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg i)) (by positivity))
    ht.le

theorem tents_bounds (he : 0 < e) (hh : 0 < h) (n : ℕ) (x : ℝ) :
    tents n e h x ∈ Icc (0:ℝ) h := by
  rw [tents_eq he]
  exact ⟨mul_nonneg hh.le (series_nn he _ _),
    mul_le_of_le_one_right hh.le (series_bounds he _ _).2⟩

theorem tents_lip (he : 0 < e) (hh : 0 < h) (hc : (n:ℝ)*(2*h) = c) (x y : ℝ) :
    |tents n e h x-tents n e h y| ≤ c*(1+e)^2*|x-y| := by
  rw [tents_eq he,tents_eq he,← mul_sub,abs_mul,abs_of_pos hh]
  apply (mul_le_mul_of_nonneg_left (series_lip he n _ _) hh.le).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),← hc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y)
    (show 0 ≤ (n:ℝ)*(2*h)*(1+e)^2 by positivity))
  exact le_of_eq (by ring)

def trainOf (n : ℕ) (hn : 0 < n) (he : 0 < e) (hh : 0 < h) (hu : 2*h ≤ η)
    (hc : (n:ℝ)*(2*h) = c) : Train (tents n e h) c η where
  n := n
  hn := hn
  h := h
  hp := hh
  small := hu
  count := hc
  zero k hk i hi := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hu' : (i:ℝ) ≤ k := by exact_mod_cast hi
    have h0 : tick n k i ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu') hn'.le
    have hm : (n:ℝ)*|tick n k i| = ↑(k-i) := by
      rw [abs_of_nonpos h0,tick,mul_neg,mul_div_cancel₀ _ hn'.ne',Nat.cast_sub hi]
      ring
    rw [tents_eq he,hm,series_zero he,mul_zero]
  deep k hk i hi := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hu' : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
    have h0 : pit n k i ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith : (i:ℝ)+1/2-k ≤ 0) hn'.le
    have hm : (n:ℝ)*|pit n k i| = ↑(k-(i+1))+1/2 := by
      rw [abs_of_nonpos h0,pit,mul_neg,mul_div_cancel₀ _ hn'.ne',Nat.cast_sub hi]
      push_cast
      ring
    rw [tents_eq he,hm,series_mid he (by omega : k-(i+1) < n),mul_one]

/-- Numerical bounds needed for the horizontal connection. -/
structure Cuts (c d η δ : ℝ) where
  B : ℝ → ℝ
  smooth : ContDiff ℝ ∞ B
  symm : ∀ t, B (-t) = B t
  quiet : ∀ᶠ x in 𝓝 (0:ℝ), B x = 0
  out : ∀ t, 1 ≤ |t| → B t = 0
  train : Train B c η
  bound : ∀ t, B t ∈ Icc (0:ℝ) δ
  lip : ∀ x y, |B x-B y| ≤ d*|x-y|

theorem cuts_exist (hc : 0 < c) (hd : c < d) (he : 0 < η) (hδ : 0 < δ) :
    Nonempty (Cuts c d η δ) := by
  obtain ⟨e,⟨hp,_⟩,hs⟩ := choose_small hd
  let a := min (η/2) δ
  have ha : 0 < a := lt_min (by positivity) hδ
  obtain ⟨n,hn⟩ := exists_nat_gt (c/(2*a))
  have hn' : (0:ℝ) < n := (by positivity : 0 < c/(2*a)).trans hn
  let h := c/(2*n)
  have hh : 0 < h := by unfold h;positivity
  have hh' : h < a := (div_lt_iff₀ (by positivity : (0:ℝ) < 2*n)).mpr
    (by linarith [(div_lt_iff₀ (by positivity : (0:ℝ) < 2*a)).mp hn])
  have hu : 2*h ≤ η := by linarith [show a ≤ η/2 from min_le_left _ _]
  have hn'' : 0 < n := by exact_mod_cast hn'
  have hcnt : (n:ℝ)*(2*h) = c := by unfold h;field_simp
  refine ⟨⟨tents n e h,tents_smooth _ _ _,tents_even _ _ _,tents_quiet hp _ _,
    fun _ => tents_zero hp _ _,trainOf n hn'' hp hh hu hcnt,?_,?_⟩⟩
  · intro t
    have hb := tents_bounds hp hh n t
    exact ⟨hb.1,hb.2.trans (hh'.le.trans (min_le_right _ _))⟩
  exact fun x y => (tents_lip hp hh hcnt x y).trans (mul_le_mul_of_nonneg_right hs.le (abs_nonneg _))

end Sharp
end Grooves
