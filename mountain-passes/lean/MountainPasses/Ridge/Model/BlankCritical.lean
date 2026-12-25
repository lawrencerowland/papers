import MountainPasses.Ridge.Model.Spine

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

theorem vertical_d (z : ℂ) :
    HasDerivAt (fun t : ℝ => (z.re:ℂ) + t • Complex.I) Complex.I z.im := by
  simpa using (((hasDerivAt_id' z.im).smul_const Complex.I).const_add (z.re:ℂ))

theorem vertical_at (z : ℂ) : (z.re:ℂ)+z.im • Complex.I = z := by
  rw [Complex.real_smul,Complex.re_add_im]

theorem ofReal_eq_iff_im (z : ℂ) : (z.re:ℂ) = z ↔ z.im = 0 := by
  simp [Complex.ext_iff,eq_comm]

theorem blank_vertical (hb : Low b) (hz : z.im ≠ 0) :
    fderiv ℝ (blank b) z Complex.I ≠ 0 := by
  have hv : HasFDerivAt (blank b) (fderiv ℝ (blank b) z) ((z.re:ℂ)+z.im • Complex.I) := by
    rw [vertical_at]
    exact ((blank_sm b).differentiable (by simp) z).hasFDerivAt
  have hh := hv.comp_hasDerivAt (l := blank b) (l' := fderiv ℝ (blank b) z) z.im (vertical_d z)
  have ht : HasDerivAt (fun t : ℝ => t^2) (2*z.im) z.im := by simpa using (hasDerivAt_id' z.im).pow 2
  have hi := (((fibre_sm b z.re).differentiable (by simp) (z.im^2)).hasDerivAt.comp z.im ht)
  have he : blank b ∘ (fun t : ℝ => (z.re:ℂ)+t • Complex.I) =
      fibre b z.re ∘ (fun t : ℝ => t^2) := by
    funext t
    simp [blank]
  rw [he] at hh
  rw [hh.unique hi]
  exact mul_ne_zero (fibre_d hb (sq_nonneg z.im)).ne (mul_ne_zero two_ne_zero hz)

theorem blank_real_d (b : Fin n → ℝ) (x : ℝ) :
    deriv (spine b) x = fderiv ℝ (blank b) x 1 := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  exact (((blank_sm b).differentiable (by simp) (x:ℂ)).hasFDerivAt.comp_hasDerivAt
    (l := blank b) (l' := fderiv ℝ (blank b) x) x h).deriv

theorem blank_crit (hb : Low b) (hz : fderiv ℝ (blank b) z = 0) :
    ∃ v, z = mark (n := n) v := by
  have hy : z.im = 0 := by
    by_contra h
    exact blank_vertical hb h (by rw [hz];rfl)
  have he := (ofReal_eq_iff_im z).mpr hy
  have hd : deriv (spine b) z.re = 0 := by rw [blank_real_d,he,hz];rfl
  rcases spine_crit hb hd with ⟨i,hi⟩|⟨j,hj⟩
  · exact ⟨.inl i,he.symm.trans (congrArg Complex.ofReal hi)⟩
  exact ⟨.inr j,he.symm.trans (congrArg Complex.ofReal hj)⟩

theorem blank_full (hb : Low b) (hz : blank b z = 1) : ∃ i : Fin (n+1), z = (peak i:ℂ) := by
  have hm : IsLocalMax (blank b) z := Eventually.of_forall (fun t => (blank_le hb t).trans_eq hz.symm)
  obtain ⟨v,rfl⟩ := blank_crit hb hm.fderiv_eq_zero
  rcases v with i|j
  · exact ⟨i,rfl⟩
  change spine b (gap j) = 1 at hz
  rw [spine_gap] at hz
  linarith [(hb j).2]

theorem blank_nonnegative (hb : Low b) (z : ℂ) : 0 ≤ blank b z ↔ z ∈ disc := by
  rw [Shell.in_disc_iff]
  constructor
  · intro hh
    by_contra! h
    rw [blank_far b (by linarith),base] at hh
    linarith
  exact fun hh => (mul_nonneg base_pos.le (sub_nonneg.mpr hh)).trans (blank_base hb z)

theorem blank_vertical_away (hb : Low b) (hj : z.re = gap j)
    (hz : z ≠ (gap j:ℂ)) : fderiv ℝ (blank b) z Complex.I ≠ 0 :=
  blank_vertical hb (fun h => hz (Complex.ext hj h))

theorem mark_ne {n : ℕ} (i : Fin (n+1)) (j : Fin n) : (peak i:ℂ) ≠ gap j :=
  fun h => Sum.inl_ne_inr (mark_inj (show mark (.inl i) = mark (n := n) (.inr j) from h))

theorem pin_dist (j : Fin n) (v : Mark n) (hv : v ≠ .inr j) :
    dx n ≤ |(mark v).re-gap j| := by
  have hne := mt (@index_inj n v (.inr j)) hv
  change dx n ≤ |loc n (index v)-loc n (index (.inr j))|
  rcases lt_or_gt_of_ne hne with hl|hl
  · linarith [loc_gap (n := n) hl,neg_le_abs (loc n (index v)-loc n (index (.inr j)))]
  linarith [loc_gap (n := n) hl,le_abs_self (loc n (index v)-loc n (index (.inr j)))]

theorem gap_dist (j k : Fin n) (h : j ≠ k) : dx n ≤ dist (gap j:ℂ) (gap k:ℂ) := by
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact pin_dist k (.inr j) (by simpa using h)

end MountainPasses.Ridge
