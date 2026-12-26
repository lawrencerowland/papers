import Water.Saw

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Water.Detour
open Paired Paired.Sard

variable {K J : Set Plane} {p q r : Plane} {s t d e a b c : ℝ} {f : Plane → ℝ}

open Classical

theorem width (hx : s ∈ strip) (hy : t ∈ strip) :
    (volume.restrict strip) (spanOpen s t) = edist t s := by
  have hs : spanOpen s t ⊆ strip := fun _ h => ordConnected_Icc.uIcc_subset hx hy (slab h)
  rw [Measure.restrict_apply (show MeasurableSet (spanOpen s t) from measurableSet_Ioo),
    inter_eq_left.mpr hs,spanOpen,Real.volume_Ioo,edist_dist,Real.dist_eq]
  rcases le_total s t with h|h
  · rw [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
  rw [max_eq_left h,min_eq_right h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]

theorem read_steps {g : ℝ → ℝ} (h : ∀ y, g y ∈ strip) (τ : ℕ → ℝ) (n : ℕ) :
    (∫⁻ x in strip, ((steps g τ n x).card : ℝ≥0∞)) =
    ∑ i ∈ Finset.range n, edist (g (τ (i+1))) (g (τ i)) := by
  let I := fun i => spanOpen (g (τ i)) (g (τ (i+1)))
  have hi (i) : MeasurableSet (I i) := measurableSet_Ioo
  let F := fun i => (I i).indicator (1 : ℝ → ℝ≥0∞)
  have hh (x : ℝ) : ((steps g τ n x).card : ℝ≥0∞) = ∑ i ∈ Finset.range n, F i x := by
    simp only [F,indicator_apply,Pi.one_apply]
    exact (Finset.sum_boole (fun i => x ∈ I i) (Finset.range n)).symm
  simp_rw [hh]
  rw [lintegral_finset_sum _ (f := F) (fun i _ => measurable_one.indicator (hi i))]
  apply Finset.sum_congr rfl
  intro i _
  exact (lintegral_indicator_one (hi i)).trans (width (h _) (h _))

def account (f : Plane → ℝ) (a : ℝ) (m : ℝ → ℝ≥0∞) :=
  ∀ x ∈ strip, ∀ A, Separated (fun y => f (x,y)) a A → (A.card : ℝ≥0∞) ≤ m x

theorem tally (T : Trip (dry f a) P Q d) (h : LeastTime f a d)
    {m : ℝ → ℝ≥0∞} (ha : account f a m) :
    eVariationOn T.X (Icc 0 d) ≤ ∫⁻ x in strip, m x := by
  apply iSup_le
  rintro ⟨n,⟨τ,hm,hi⟩⟩
  rw [← read_steps T.X_in]
  apply setLIntegral_mono' measurableSet_Icc
  intro x hx
  obtain ⟨A,hA,he⟩ := visits h T hm hi n x
  exact (congrArg Nat.cast he.symm).trans_le (ha x hx A hA)


def elapsed (g : ℝ → ℝ) := variationOnFromTo g univ 0

theorem paid {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (h : s ≤ t) :
    |g s-g t| ≤ elapsed g t - elapsed g s ∧ elapsed g t - elapsed g s ≤ t-s := by
  have hv := hg.locallyBoundedVariationOn univ
  have he := variationOnFromTo.add hv (mem_univ (0:ℝ)) (mem_univ s) (mem_univ t)
  rw [elapsed,← he,add_sub_cancel_left,variationOnFromTo.eq_of_le _ _ h]
  constructor
  · rw [← Real.dist_eq]
    exact (hv s t (mem_univ _) (mem_univ _)).dist_le
      ⟨mem_univ _,left_mem_Icc.mpr h⟩ ⟨mem_univ _,right_mem_Icc.mpr h⟩
  have hm := hg.lipschitzOnWith.comp_eVariationOn_le
    (mapsTo_univ id (univ ∩ Icc s t))
  have hh := (monotone_id.monotoneOn (s := (univ : Set ℝ))).eVariationOn_le
    (mem_univ s) (mem_univ t)
  rw [ENNReal.coe_one,one_mul] at hm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm.trans hh)).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr h))

theorem paid_cont {g : ℝ → ℝ} (hg : LipschitzWith 1 g) : Continuous (elapsed g) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    obtain ⟨hi,hu⟩ := paid hg h
    constructor <;> linarith [abs_nonneg (g s-g t)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  obtain ⟨hi,hu⟩ := paid hg h
  constructor <;> linarith [abs_nonneg (g t-g s)]

theorem Trip.X_lip (T : Trip (dry f a) P Q d) : LipschitzWith 1 T.X := by
  have hh := LipschitzWith.prod_fst.comp T.lipschitz
  rwa [one_mul] at hh

theorem min_length (T : Trip (dry f a) P Q d) (h : LeastTime f a d) :
    ENNReal.ofReal d ≤ eVariationOn T.X (Icc 0 d) + eVariationOn T.swap.X (Icc 0 d) := by
  let v := fun s => elapsed T.X s + elapsed T.swap.X s
  have hc : Continuous v := (paid_cont T.X_lip).add (paid_cont T.swap.X_lip)
  have hm := clock T.nonneg (γ := T.go) (fun t _ => T.inside t) hc.continuousOn (by
    intro s _ t _ hs
    change |T.X s-T.X t|+|T.swap.X s-T.swap.X t| ≤ v t-v s
    unfold v
    linarith [(paid T.X_lip hs).1,(paid T.swap.X_lip hs).1])
  rw [T.start,T.stop] at hm
  have hn := h _ hm
  have h₁ := (T.X_lip.locallyBoundedVariationOn univ) 0 d (mem_univ _) (mem_univ _)
  have h₂ := (T.swap.X_lip.locallyBoundedVariationOn univ) 0 d (mem_univ _) (mem_univ _)
  simp only [univ_inter] at h₁ h₂
  simp only [v,elapsed,variationOnFromTo.self,variationOnFromTo.eq_of_le _ _ T.nonneg,
    univ_inter,add_zero,sub_zero] at hn
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩),
    ENNReal.toReal_add h₁ h₂]
  exact hn

theorem from_accounts (T : Trip (dry f a) P Q d) (h : LeastTime f a d)
    {m n : ℝ → ℝ≥0∞} (hm : account f a m) (hn : account (other f) a n) :
    ENNReal.ofReal d ≤ (∫⁻ x in strip, m x) + ∫⁻ x in strip, n x :=
  (min_length T h).trans (add_le_add (tally T h hm) (tally T.swap h.swap hn))

end Water.Detour
