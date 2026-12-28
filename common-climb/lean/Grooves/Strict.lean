import Grooves.Main

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape Route
variable {f : Plane → ℝ} {L : ℝ}

/-- Smoothness at the top creates an interval of strictly slower change. -/
theorem quiet (hf : Admissible f) (hL : 0 < L) :
    ∃ e ∈ Ioc (0:ℝ) 1, ∀ s t, 0 ≤ s → s ≤ t → t ≤ e →
      |f (a₁ s)-f (a₁ t)| ≤ L/2*(t-s) := by
  let g := f ∘ a₁
  have hs : ContDiff ℝ ∞ g := hf.smooth.comp (by unfold a₁;fun_prop)
  have hm : IsLocalMax g 0 := by
    have hm₁ : IsLocalMaxOn f frame (a₁ 0) :=
      (hf.maxima _ (in₁ _ (by simp))).mpr (Or.inl (by norm_num [a₁]))
    have hi : Icc (-1:ℝ) 1 ⊆ a₁ ⁻¹' frame := by
      intro t ht
      change a₁ t ∈ frame
      rw [← square_eq]
      change -1-t ∈ strip ∧ (-1:ℝ) ∈ strip
      exact ⟨⟨by linarith [ht.2],by linarith [ht.1]⟩,by norm_num [strip]⟩
    exact (hm₁.comp_continuousOn hi (by unfold a₁;fun_prop) (by norm_num)).isLocalMax
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hv : {s | ‖deriv g s‖ < L/2} ∈ 𝓝 (0:ℝ) :=
    (hs.continuous_deriv (by simp)).norm.continuousAt.preimage_mem_nhds
      (gt_mem_nhds (by rw [hm.deriv_eq_zero,norm_zero];linarith))
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp hv
  let e := min (r/2) 1
  have he : e ∈ Ioc (0:ℝ) 1 := ⟨lt_min (by linarith) (by norm_num),min_le_right _ _⟩
  have hbd (s : ℝ) (h : s ∈ Icc (0:ℝ) e) : ‖deriv g s‖ ≤ L/2 := by
    apply le_of_lt
    apply ha
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg h.1]
    linarith [h.2,show e ≤ r/2 from min_le_left _ _]
  refine ⟨e,he,?_⟩
  intro s t h0 hst ht
  have h := (convex_Icc (0:ℝ) e).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hs.differentiable (by simp) x) hbd
    ⟨h0.trans hst,ht⟩ ⟨h0,hst.trans ht⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm s t,
    abs_of_nonneg (sub_nonneg.mpr hst)] at h
  exact h

theorem saving (hf : Admissible f) (hc : SlopeCap f L) :
    ∃ b < (L+800)/2, Account (f ∘ a₁) 0 1 b := by
  obtain ⟨h1,h2⟩ := first_endpoints hf
  have hg (s t : ℝ) (ha : 0 ≤ s) (hst : s ≤ t) (hb : t ≤ 1) :
      |f (a₁ s) - f (a₁ t)| ≤ L*(t-s) := by
    have h := (hc.2 _ (in₁ s ⟨ha,hst.trans hb⟩) _ (in₁ t ⟨ha.trans hst,hb⟩)).trans
      (mul_le_mul_of_nonneg_left (speed₁ euclidean s t) hc.1)
    rwa [abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr hst)] at h
  have hL : 0 < L := by
    have hp := hg 0 1 le_rfl zero_le_one le_rfl
    rw [h1,h2] at hp
    linarith [le_abs_self ((800:ℝ)-0)]
  obtain ⟨e,he,hq⟩ := quiet hf hL
  let v := fun t => L*t - (L/2)*min t e
  have hv (s t : ℝ) (ha : 0 ≤ s) (hst : s ≤ t) (hb : t ≤ 1) :
      |f (a₁ s) - f (a₁ t)| ≤ v t - v s := by
    unfold v
    rcases le_total t e with h|h
    · rw [min_eq_left h,min_eq_left (hst.trans h)]
      linarith [hq s t ha hst h]
    rw [min_eq_right h]
    rcases le_total e s with j|j
    · rw [min_eq_right j]
      linarith [hg s t ha hst hb]
    rw [min_eq_left j]
    exact (abs_sub_le _ (f (a₁ e)) _).trans
      (by linarith [hq s e ha j le_rfl,hg e t he.1.le h hb])
  refine ⟨(L+800-(L/2)*e)/2,by nlinarith [he.1,mul_pos hL he.1],
    fun t => (v t - f (a₁ t))/2,?_,?_⟩
  · simp only [v,h1,h2,min_eq_left he.1.le,min_eq_right he.2]; linarith
  intro s t ha hst hb
  obtain ⟨u,j⟩ := abs_le.mp (hv s t ha hst hb)
  simp only [Function.comp_apply]
  constructor <;> linarith

theorem strict_route (N : Ruler) : ∃ T : Journey N P Q 8,
    ∀ f L, Admissible f → SlopeCap f L → ∃ b < L, climbsAtMost f T b := by
  obtain ⟨T,hT⟩ := assemble N
  refine ⟨T,?_⟩
  intro f L hf hc
  obtain ⟨b,hb,hh⟩ := saving hf hc
  exact ⟨b+(L-800)/2,by linarith,(ascent_iff hf T).mp (hT f L b hf hc hh)⟩

theorem finite_saving (N : Ruler) {F : TerrainSet} (hF : F.Finite)
    (hf : ∀ f ∈ F, Admissible f ∧ SlopeCap f L) : ∃ b < L, OneWalk N F b 8 := by
  obtain ⟨T,hT⟩ := strict_route N
  suffices h : ∃ b < L, ∀ f ∈ F, Account (f ∘ T.go) 0 8 b by
    obtain ⟨b,hb,h⟩ := h
    exact ⟨b,hb,T,fun f m => (ascent_iff (hf f m).1 T).mp (h f m)⟩
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨L-1,by linarith,by simp⟩
  | @insert u F _ _ ih =>
    obtain ⟨hu,hc⟩ := hf u (mem_insert _ _)
    obtain ⟨b,hb,h⟩ := ih (fun f m => hf f (mem_insert_of_mem _ m))
    obtain ⟨d,hd,h'⟩ := hT u L hu hc
    refine ⟨max b d,max_lt hb hd,?_⟩
    rintro v (rfl|m)
    · exact ((ascent_iff hu T).mpr h').bigger (le_max_right _ _)
    exact (h v m).bigger (le_max_left _ _)

end Grooves
