import Water.Potential

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
namespace Model
open MountainPasses

/-! The same two marked locations work for every modulus. -/

def peak : ℂ := ((1/4:ℝ) : ℂ)
def top (ω : ℝ → ℝ) := 2*Y ω (1/8)

variable {ω : ℝ → ℝ} {t : ℝ} (h : Modulus ω)

@[simp] theorem peak_re : peak.re = 1/4 := rfl
@[simp] theorem peak_im : peak.im = 0 := rfl
@[simp] theorem peak_norm : ‖peak‖ = 1/4 := by norm_num [peak]
@[simp] theorem at_zero (ω : ℝ → ℝ) : terrain ω 0 = 0 := by simp [terrain]

theorem peak_ne : peak ≠ -peak := by
  intro he
  have hh := congrArg Complex.re he
  norm_num at hh

theorem peak_inside : peak ∈ inside ∧ -peak ∈ inside := by norm_num [inside]

include h

theorem top_pos : 0 < top ω := mul_pos (by norm_num) (Y_pos h (by norm_num))

theorem summit (t : ℝ) : X ω t ≤ top ω ∧ (X ω t = top ω ↔ |t| = 1/4) := by
  unfold top
  rcases le_total |t| (1/8) with ht|ht
  · rw [X_central h ht,← Y_abs ω t]
    have hl := (Y_strict h).monotoneOn (show |t| ∈ Ici 0 from abs_nonneg t)
      (show (1/8:ℝ) ∈ Ici 0 by norm_num) ht
    have hp : 0 < Y ω (1/8) := Y_pos h (by norm_num)
    exact ⟨by linarith,by constructor <;> intro <;> linarith⟩
  rw [← X_abs ω t,X_side h ht]
  refine ⟨sub_le_self _ (Y_nonneg h _),?_⟩
  constructor
  · intro he
    by_contra hn
    have hv := Y_pos h (sub_ne_zero.mpr hn)
    linarith
  intro he
  rw [he,sub_self,Y_zero,sub_zero]

theorem summits (z : ℂ) :
    terrain ω z ≤ top ω ∧ (terrain ω z = top ω ↔ z = peak ∨ z = -peak) := by
  obtain ⟨hl,he⟩ := summit h z.re
  have hn := Y_nonneg h z.im
  have haxis : (|z.re| = 1/4 ∧ z.im = 0) ↔ z = peak ∨ z = -peak := by
    rw [abs_eq (by norm_num : (0:ℝ) ≤ 1/4)]
    simp only [Complex.ext_iff,Complex.neg_re,Complex.neg_im,peak_re,peak_im,neg_zero,or_and_right]
  rw [terrain,← haxis,← he]
  refine ⟨by linarith,?_⟩
  constructor
  · intro ha
    exact ⟨by linarith,by by_contra hn'; linarith [Y_pos h hn']⟩
  rintro ⟨ha,hb⟩
  rw [ha,hb,Y_zero,sub_zero]

theorem strict_peaks :
    (∀ᶠ z in 𝓝[≠] peak, terrain ω z < terrain ω peak) ∧
    (∀ᶠ z in 𝓝[≠] (-peak), terrain ω z < terrain ω (-peak)) := by
  rw [(summits h peak).2.mpr (Or.inl rfl),(summits h (-peak)).2.mpr (Or.inr rfl)]
  constructor
  · filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds peak_ne),
      self_mem_nhdsWithin] with z hzq hzp
    exact lt_of_le_of_ne (summits h z).1 (fun he => ((summits h z).2.mp he).elim hzp hzq)
  · filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds peak_ne.symm),
      self_mem_nhdsWithin] with z hzp hzq
    exact lt_of_le_of_ne (summits h z).1 (fun he => ((summits h z).2.mp he).elim hzp hzq)

theorem critical (z : ℂ) :
    ∇ (terrain ω) z = 0 ↔ z = 0 ∨ z = peak ∨ z = -peak := by
  rw [gradient,LinearIsometryEquiv.map_eq_zero_iff,differential h]
  have he (a b : ℝ) : a • Complex.reCLM - b • Complex.imCLM = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro hd
      have hx := DFunLike.congr_fun hd (1:ℂ)
      have hy := DFunLike.congr_fun hd Complex.I
      simpa using And.intro hx hy
    rintro ⟨rfl,rfl⟩
    simp
  rw [he,phi_zero_iff h,phi_zero_iff h,bend_zero_iff]
  simp only [Complex.ext_iff,Complex.neg_re,Complex.neg_im,peak_re,peak_im,neg_zero,or_and_right,
    Complex.zero_re,Complex.zero_im]

theorem boundary {z : ℂ} (hz : z ∈ sphere (0:ℂ) 1) : terrain ω z < 0 := by
  rw [terrain,← X_abs,← Y_abs]
  rcases le_total (3/4) |z.re| with hx|hx
  · rw [X_side h (by linarith)]
    have hh := Y_large h (show 1/2 ≤ |z.re|-1/4 by linarith)
    linarith [Y_nonneg h |z.im|]
  have hn : ‖z‖ = 1 := by simpa using hz
  have he := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply,hn] at he
  have hy : 1/2 ≤ |z.im| := by
    by_contra! hlt
    nlinarith [sq_le_sq.mpr (hx.trans (le_abs_self _)),sq_lt_sq.mpr (hlt.trans_le (le_abs_self _))]
  exact sub_neg.mpr ((summit h _).1.trans_lt (Y_large h hy))

theorem X_bridge (ht : |t| ≤ 1/4) : 0 ≤ X ω t := by
  rcases le_total |t| (1/8) with h'|h'
  · rw [X_central h h']
    exact Y_nonneg h _
  rw [← X_abs ω t,X_side h h',← Y_abs ω (|t|-1/4)]
  have hl : |(|t|-1/4)| ≤ 1/8 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hm := (Y_strict h).monotoneOn
    (show |(|t|-1/4)| ∈ Ici (0:ℝ) from abs_nonneg (|t|-1/4))
    (show (1/8:ℝ) ∈ Ici 0 by norm_num) hl
  linarith [Y_nonneg h (1/8)]

theorem bridge : JoinedIn (high (terrain ω) 0) peak (-peak) := by
  have hle : -(1/4:ℝ) ≤ 1/4 := by norm_num
  have hc := ((convex_Icc (𝕜 := ℝ) (-(1/4)) (1/4)).isPathConnected
    ⟨_,left_mem_Icc.mpr hle⟩).image Complex.continuous_ofReal
  refine (hc.joinedIn _ ⟨_,right_mem_Icc.mpr hle,rfl⟩
    _ ⟨_,left_mem_Icc.mpr hle,Complex.ofReal_neg _⟩).mono ?_
  rintro _ ⟨t,ht,rfl⟩
  have ht' := abs_le.mpr ht
  refine ⟨by simpa [disc,Complex.norm_real,Real.norm_eq_abs] using (show |t| ≤ 1 by linarith),?_⟩
  change 0 ≤ terrain ω (t:ℂ)
  rw [terrain,Complex.ofReal_re,Complex.ofReal_im,Y_zero,sub_zero]
  exact X_bridge h ht'

omit h in
theorem crossing (γ : Path peak (-peak)) : ∃ z ∈ range γ, z.re = 0 :=
  (isPreconnected_range γ.continuous).intermediate_value
    (show -peak ∈ range γ from ⟨1,γ.target⟩) (show peak ∈ range γ from ⟨0,γ.source⟩)
    Complex.continuous_re.continuousOn (show (0:ℝ) ∈ Icc (-peak).re peak.re by norm_num)

theorem through_zero (γ : Path peak (-peak)) (hg : range γ ⊆ high (terrain ω) 0) :
    (0:ℂ) ∈ range γ := by
  obtain ⟨z,hz,hx⟩ := crossing γ
  have hh := (hg hz).2
  rw [terrain,hx,X_zero] at hh
  have hy : z.im = 0 := by by_contra hn; linarith [Y_pos h hn]
  have he : z = 0 := Complex.ext hx hy
  exact he ▸ hz

theorem pass_zero : passHeight (terrain ω) peak (-peak) = 0 := by
  have hf := (budget h).cont
  apply le_antisymm
  · apply csSup_le (minima_nonempty hf (inside_subset peak_inside.1)
      (inside_subset peak_inside.2))
    rintro m ⟨γ,_,hm⟩
    obtain ⟨z,hz,hx⟩ := crossing γ
    have hv := hm.2 (mem_image_of_mem (terrain ω) hz)
    rw [terrain,hx,X_zero] at hv
    exact hv.trans (sub_nonpos.mpr (Y_nonneg h _))
  obtain ⟨γ,hγ⟩ := bridge h
  have hsub : range γ ⊆ disc := range_subset_iff.mpr (fun t => (hγ t).1)
  obtain ⟨m,hm⟩ := ((isCompact_range γ.continuous).image_of_continuousOn
    (hf.mono hsub)).exists_isLeast ((range_nonempty γ).image (terrain ω))
  refine le_trans ?_ (le_csSup (minima_bdd _ _ _) ⟨γ,hsub,hm⟩)
  obtain ⟨_,⟨t,rfl⟩,rfl⟩ := hm.1
  exact (hγ t).2

theorem interior_pass : InteriorPass (terrain ω) peak (-peak) 0 := by
  refine ⟨peak_inside.1,peak_inside.2,peak_ne,(pass_zero h).symm,?_,?_,?_⟩
  · exact (top_pos h).trans_eq ((summits h peak).2.mpr (Or.inl rfl)).symm
  · exact (top_pos h).trans_eq ((summits h (-peak)).2.mpr (Or.inr rfl)).symm
  rintro ⟨z,hz,he⟩
  exact (boundary h hz).ne he

theorem room : Room (terrain ω) peak (-peak) 0 (1/4) := by
  intro z _ hz hd
  have h0 := (critical h z).mp (by rw [gradient,hd,map_zero])
  have he : z = 0 := h0.resolve_right (fun hp =>
    (top_pos h).ne ((hz.symm.trans ((summits h z).2.mpr hp))))
  rw [he]
  refine ⟨ball_subset_ball (by norm_num : (1/4:ℝ) ≤ 1),by simp,by simp⟩

open Twin (axisChart rect rectOpen rectEquiv) in
theorem saddle : OrdinarySaddle (terrain ω) 0 := by
  have hp : (0:ℝ) < 1/8 := by norm_num
  have hm : StrictMonoOn (Y ω) (Icc 0 (1/8)) :=
    (Y_strict h).mono Icc_subset_Ici_self
  obtain ⟨V,hV,hV0,e,e0,e2⟩ := axisChart hp (Y_c1 h).continuous
    (Y_neg ω) (Y_zero ω) hm
  let S := Ioo (-(1/8:ℝ)) (1/8)
  let H := ((rectEquiv S S).trans (e.prodCongr e)).trans (rectEquiv V V).symm
  have h0 : (0:ℝ) ∈ S := ⟨neg_lt_zero.mpr hp,hp⟩
  refine ⟨rect S S,rect V V,rectOpen isOpen_Ioo isOpen_Ioo,⟨h0,h0⟩,
    ?_,rectOpen hV hV,⟨hV0,hV0⟩,H,?_,?_⟩
  · intro z hz
    have hx : |z.re| < 1/8 := abs_lt.mpr hz.1
    have hy : |z.im| < 1/8 := abs_lt.mpr hz.2
    have hn := Complex.sq_norm z
    rw [Complex.normSq_apply] at hn
    simp only [inside,mem_ball,dist_zero_right]
    nlinarith [sq_lt_sq.mpr (hx.trans_le (le_abs_self _)),
      sq_lt_sq.mpr (hy.trans_le (le_abs_self _))]
  · intro z hz
    apply Complex.ext
    · exact e0 ⟨z.val.re,z.property.1⟩ (congrArg Complex.re hz)
    · exact e0 ⟨z.val.im,z.property.2⟩ (congrArg Complex.im hz)
  intro z
  rw [at_zero,zero_add,terrain,X_central h (abs_lt.mpr z.property.1).le]
  exact congrArg₂ (· - ·) (e2 ⟨z.val.re,z.property.1⟩).symm
    (e2 ⟨z.val.im,z.property.2⟩).symm

end Model
end Water
