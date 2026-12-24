import Paired.RegularBand
import Paired.CriticalCover
import Paired.Walking
import Mathlib.Topology.MetricSpace.Thickening

/-! §8. The observation is a measure, with no marked pass or reference
terrain built into it. The supremum runs over all continuous walks in
the square. A choice need not be attained by any single walk. -/
noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits Real
open scoped ContDiff
namespace Paired
open Sard

def floors (f : Plane → ℝ) := {r | ∃ X Y, Walk X Y ∧ ∀ t ∈ times, r ≤ f (X t,Y t)}
def bestPass (f : Plane → ℝ) := sSup (floors f)

/-- A representative on the plane. Only its restriction to the square
enters the observations. See `smooth_extension` for the neighbourhood convention. -/
structure Admissible (f : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  rim : ∀ p ∈ frame, p ∉ Sard.inner → f p = 0
  pos : ∀ p ∈ Sard.inner, 0 < f p
  left : f (-1,-1) = 800
  right : f (1,1) = 800
  maxima : ∀ p ∈ frame, IsLocalMaxOn f frame p ↔ p = (-1,-1) ∨ p = (1,1)

def choices (μ : Measure ℝ) :=
  {s | ∃ f : Plane → ℝ, Admissible f ∧ Measure.map f ground = μ ∧ bestPass f = s}

def fold (δ x : ℝ) :=
  x * (smoothTransition (1+(2-x)/δ) * smoothTransition (1+(x+2)/δ))

theorem fold_on {δ x : ℝ} (hd : 0 < δ) (hx : x ∈ strip) : fold δ x = x := by
  unfold fold
  rw [smoothTransition.one_of_one_le
    (show 1 ≤ 1+(2-x)/δ by linarith [div_nonneg (sub_nonneg.mpr hx.2) hd.le]),
    smoothTransition.one_of_one_le
    (show 1 ≤ 1+(x+2)/δ by linarith [div_nonneg (by linarith [hx.1] : 0 ≤ x+2) hd.le])]
  ring

theorem fold_into {δ : ℝ} (hd : 0 < δ) (x : ℝ) :
    ∃ t ∈ strip, dist (fold δ x) t < δ := by
  have hh : |fold δ x| < 2 + δ := by
    unfold fold
    by_cases hl : 2 + δ ≤ x
    · rw [smoothTransition.zero_of_nonpos (show 1+(2-x)/δ ≤ 0 by field_simp;linarith),
        zero_mul,mul_zero,abs_zero]
      linarith
    by_cases hr : x ≤ -(2+δ)
    · rw [smoothTransition.zero_of_nonpos (show 1+(x+2)/δ ≤ 0 by field_simp;linarith),
        mul_zero,mul_zero,abs_zero]
      linarith
    rw [abs_mul,abs_of_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))]
    apply lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _)
      (mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)))
    exact abs_lt.mpr ⟨lt_of_not_ge hr,lt_of_not_ge hl⟩
  rw [abs_lt] at hh
  rcases le_total (-2) (fold δ x) with h|h
  · rcases le_total (fold δ x) 2 with k|k
    · exact ⟨_,⟨h,k⟩,by rwa [dist_self]⟩
    exact ⟨2,by norm_num [strip],by rw [Real.dist_eq,abs_lt];constructor <;> linarith⟩
  exact ⟨-2,by norm_num [strip],by rw [Real.dist_eq,abs_lt];constructor <;> linarith⟩

theorem smooth_extension {f : Plane → ℝ} {U : Set Plane} (ho : IsOpen U) (hu : frame ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) : ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f frame := by
  obtain ⟨δ,hd,he⟩ := frame_compact.exists_thickening_subset_open ho hu
  let F := fun p : Plane => (fold δ p.1,fold δ p.2)
  have hs : ContDiff ℝ ∞ F := by
    have ht : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    unfold F fold
    fun_prop
  refine ⟨f ∘ F,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    obtain ⟨x,hx,hdx⟩ := fold_into hd p.1
    obtain ⟨y,hy,hdy⟩ := fold_into hd p.2
    have hh : F p ∈ U := he (mem_thickening_iff.mpr ⟨(x,y),by rw [← square_eq];exact ⟨hx,hy⟩,
      by rw [Prod.dist_eq];exact max_lt hdx hdy⟩)
    exact (hf.contDiffAt (ho.mem_nhds hh)).comp p hs.contDiffAt
  intro p hp
  rw [← square_eq] at hp
  simp only [Function.comp_apply,F,fold_on hd hp.1,fold_on hd hp.2]

theorem walk_in {X Y : ℝ → ℝ} (hw : Walk X Y) {t : ℝ} (ht : t ∈ times) :
    (X t,Y t) ∈ frame := square_eq ▸ hw.2.2.2.2.2.2 t ht

theorem floors_bdd (f : Plane → ℝ) : BddAbove (floors f) := by
  refine ⟨f (-1,-1),?_⟩
  rintro r ⟨X,Y,hw,h⟩
  simpa [hw.2.2.1,hw.2.2.2.1] using h (-1) (by norm_num [times])

theorem floors_positive {f : Plane → ℝ} (h : Admissible f) :
    ∃ r ∈ floors f, 0 < r := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (s := times)
    ⟨0,by norm_num [times]⟩ (h.smooth.continuous.comp
      (show Continuous (fun x : ℝ => (x,x)) from continuous_id.prodMk continuous_id)).continuousOn
  refine ⟨f (t,t),⟨id,id,diagonal_walk,fun _ hx => hm hx⟩,h.pos _ ?_⟩
  have ht' : t ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact ⟨ht',ht'⟩

theorem floors_nonempty {f : Plane → ℝ} (h : Admissible f) : (floors f).Nonempty := by
  obtain ⟨r,hr,_⟩ := floors_positive h
  exact ⟨r,hr⟩

theorem greatest_pass {f : Plane → ℝ} {r : ℝ} (h : ∀ x, x ∈ floors f ↔ x ≤ r) :
    bestPass f = r := (show IsGreatest (floors f) r from
      ⟨(h r).mpr le_rfl,fun x hx => (h x).mp hx⟩).csSup_eq

theorem Admissible.ceiling {f : Plane → ℝ} (h : Admissible f) :
    ∀ p ∈ frame, f p ≤ 800 ∧ (f p = 800 → p = (-1,-1) ∨ p = (1,1)) := by
  have he (x : Plane) (hx : x ∈ frame) (hm : IsMaxOn f frame x) :
      x = (-1,-1) ∨ x = (1,1) := (h.maxima x hx).mp
    (show ∀ᶠ t in 𝓝[frame] x, f t ≤ f x from
      eventually_mem_set.mpr self_mem_nhdsWithin |>.mono fun _ ht => hm ht)
  obtain ⟨x,hx,hm⟩ := frame_compact.exists_isMaxOn
    ⟨(0,0),by norm_num [frame,Prod.le_def]⟩ h.smooth.continuous.continuousOn
  have hh : f x = 800 := (he x hx hm).elim (fun e => e.symm ▸ h.left) (fun e => e.symm ▸ h.right)
  intro p hp
  refine ⟨(hm hp).trans_eq hh,fun ht => he p hp ?_⟩
  intro q hq
  exact (hm hq).trans_eq (hh.trans ht.symm)

theorem pass_inside {f : Plane → ℝ} (h : Admissible f) : bestPass f ∈ Ioo (0:ℝ) 800 := by
  obtain ⟨r,hr,hp⟩ := floors_positive h
  refine ⟨hp.trans_le (le_csSup (floors_bdd f) hr),?_⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (s := strip)
    ⟨0,by norm_num [strip]⟩ (h.smooth.continuous.comp (show Continuous (fun t : ℝ => (t,0))
      from continuous_id.prodMk continuous_const)).continuousOn
  have hh := h.ceiling (x,0) (by rw [← square_eq];exact ⟨hx,by norm_num [strip]⟩)
  apply lt_of_le_of_lt _ (lt_of_le_of_ne hh.1 fun he => by
    have hn := hh.2 he; norm_num at hn)
  apply csSup_le (floors_nonempty h)
  rintro b ⟨X,Y,hw,hb⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hw.2.1
    (show (0:ℝ) ∈ Icc (Y (-1)) (Y 1) by rw [hw.2.2.2.1,hw.2.2.2.2.2.1];norm_num)
  have hv := hb t ht
  rw [he] at hv
  exact hv.trans (hm (hw.2.2.2.2.2.2 t ht).1)

theorem choices_inside (μ : Measure ℝ) : choices μ ⊆ Ioo (0:ℝ) 800 := by
  rintro _ ⟨f,h,_,rfl⟩
  exact pass_inside h

end Paired
