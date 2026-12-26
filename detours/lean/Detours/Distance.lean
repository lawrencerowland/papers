import Detours.Average

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


variable {δ s a M A d : ℝ} {k : ℕ} {f : Plane → ℝ}

/-- Distance with the map ruler, at a specified clearance below the best floor. -/
def L (f : Plane → ℝ) (δ : ℝ) : ℝ := sInf {d | crosses f (bestPass f - δ) d}

theorem attained (hf : Admissible f) (hd : 0 < δ) :
    crosses f (bestPass f - δ) (L f δ) ∧ LeastTime f (bestPass f - δ) (L f δ) := by
  obtain ⟨d,h,h'⟩ := fastest hf.smooth.continuous (known hf (sub_lt_self _ hd))
  have ht : IsLeast {r | crosses f (bestPass f - δ) r} d := ⟨h,fun _ hr => h' _ hr⟩
  rw [L,ht.csInf_eq]
  exact ⟨h,h'⟩

def law (f : Plane → ℝ) := Measure.map f ground

theorem area (hf : Admissible f) (S : Set ℝ) : law f S ≤ 16 := by
  apply (measure_mono (subset_univ _)).trans
  rw [law, Measure.map_apply hf.smooth.continuous.measurable MeasurableSet.univ,
    preimage_univ,Water.Detour.mass]

theorem at_scale (hf : Admissible f) (hm : 0 < M) (hg : Grid f k M) (hd : 0 < δ)
    (hA : 0 ≤ A) (ha : a ≤ 1) (hk : 2 ≤ (k:ℝ)*a)
    (h : ∀ b > 0, law f (band (bestPass f) (δ+b)) ≤ ENNReal.ofReal (A * (δ+b)^a)) :
    L f δ ≤ k * (8 + 12*A*(M*4^k)^a) := by
  have hh : 0 < k := Nat.pos_of_ne_zero (by intro he; norm_num [he] at hk)
  apply bound (μ := Measure.map f ground) hm hd hA ha hk h
  intro t ht
  obtain ⟨e,he,hl⟩ := fastest hf.smooth.continuous (known hf ht.2)
  exact (ENNReal.ofReal_le_ofReal ((attained hf hd).2 e (lower he ht.1.le))).trans
    (scan hf.smooth.continuous hm hh hg he.some hl)

theorem choose_grid (hf : Admissible f) (ha : 0 < a) :
    ∃ (k : ℕ) (M : ℝ), 0 < M ∧ Grid f k M ∧ 2 ≤ (k:ℝ)*a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/a)
  have h : 2 ≤ (k:ℝ)*a := ((div_lt_iff₀ ha).mp hk).le
  obtain ⟨M,hm,hg⟩ := grid_exists hf.smooth (show 0 < k from
    Nat.pos_of_ne_zero (by intro he; norm_num [he] at h))
  exact ⟨k,M,hm,hg,h⟩

theorem power_bound (hf : Admissible f) (hm : 0 < M) (hg : Grid f k M)
    (ha : 0 < a) (ha' : a ≤ 1) (hk : 2 ≤ (k:ℝ)*a) (hd : 0 < δ) :
    L f δ ≤ k * (8 + 12*(16/δ^a)*(M*4^k)^a) := by
  apply at_scale hf hm hg hd (by positivity) ha' hk
  intro b hb
  apply (area hf _).trans
  rw [← ENNReal.ofReal_ofNat (n := 16)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hd.le (by linarith) ha.le) (by norm_num)


theorem vanish {p : ℝ} (hp : 0 < p) :
    Tendsto (fun δ : ℝ => δ^p) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow hp.ne'] using
    (Real.continuous_rpow_const hp.le).continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0) |>.tendsto

/-- For one fixed smooth hill, the detour is smaller in order than every inverse power. -/
theorem subpower (hf : Admissible f) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun δ : ℝ => δ^p * L f δ) (𝓝[>] 0) (𝓝 0) := by
  let a := min (p/2) 1
  have ha : 0 < a := by unfold a; positivity
  have hap : 0 < p-a := by linarith [show a ≤ p/2 from min_le_left _ _]
  obtain ⟨k,M,hm,hg,hk⟩ := choose_grid hf ha
  have ht : Tendsto (fun δ : ℝ => k * (8*δ^p + 192*(M*4^k)^a*δ^(p-a)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((vanish hp).const_mul 8).add
      ((vanish hap).const_mul (192*(M*4^k)^a))).const_mul (k:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hd
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (hd : 0 < δ)) _)
      (attained hf hd).1.some.nonneg
  filter_upwards [self_mem_nhdsWithin] with δ hd
  change 0 < δ at hd
  apply (mul_le_mul_of_nonneg_left (power_bound hf hm hg ha (min_le_right _ _) hk hd)
    (show 0 ≤ δ^p by positivity)).trans
  rw [Real.rpow_sub hd]
  exact le_of_eq (by ring)

end Detours
