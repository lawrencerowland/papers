import Water.Result

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff
namespace Water.Precision
open Paired Paired.Sard Paired.Layout
open Spiral Wrap
open Trade

/-! A compact family of rescaled pieces. An amplitude h² pays for
two differentiations on the spatial scale h. Only one piece is needed
near each point, independently of the size of the configuration. -/

abbrev Data := Plane × Plane × Plane

def zoom (h : ℝ) (a c p : Plane) : Data := (a,p,h⁻¹ • (p-c))
def magnify (h : ℝ) : Plane →L[ℝ] Data :=
  (0 : Plane →L[ℝ] Plane).prod
    ((ContinuousLinearMap.id ℝ Plane).prod (h⁻¹ • ContinuousLinearMap.id ℝ Plane))

theorem zoom_eq (h : ℝ) (a c p : Plane) :
    zoom h a c p = (a,(0:Plane),-(h⁻¹ • c)) + magnify h p := by
  simp [zoom,magnify,sub_eq_add_neg,add_comm]

variable {h : ℝ} {a c p : Plane} {F : Data → ℝ} {n : ℕ}

theorem magnify_norm (hh : h ∈ Ioc (0:ℝ) 1) : ‖magnify h‖ ≤ h⁻¹ := by
  have hi := inv_pos.mpr hh.1
  apply ContinuousLinearMap.opNorm_le_bound _ hi.le
  intro v
  change ‖((0:Plane),v,h⁻¹ • v)‖ ≤ _
  change max ‖(0:Plane)‖ (max ‖v‖ ‖h⁻¹ • v‖) ≤ _
  simp only [norm_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hi]
  exact max_le (by positivity) (max_le (le_mul_of_one_le_left (norm_nonneg _)
    ((one_le_inv₀ hh.1).mpr hh.2)) le_rfl)

theorem zoom_smooth (h : ℝ) (a c : Plane) : ContDiff ℝ ∞ (zoom h a c) := by
  unfold zoom;fun_prop

theorem scaled_norm (hF : ContDiff ℝ ∞ F) (hh : h ∈ Ioc (0:ℝ) 1)
    (hn : n ≤ 2) (p a c : Plane) :
    ‖iteratedFDeriv ℝ n (h^2 • (F ∘ zoom h a c)) p‖ ≤
      ‖iteratedFDeriv ℝ n F (zoom h a c p)‖ := by
  let t : Data := (a,0,-(h⁻¹ • c))
  let G := fun x => F (t+x)
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_const.add contDiff_id)
  have he : F ∘ zoom h a c = G ∘ magnify h := by
    funext v
    rw [Function.comp_apply,zoom_eq]
    rfl
  have hn' : (n : WithTop ℕ∞) ≤ ∞ := by norm_cast;exact le_top
  rw [iteratedFDeriv_const_smul_apply ((hF.comp (zoom_smooth h a c)).contDiffAt.of_le hn'),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),he,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hG _ hn']
  apply le_trans (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (sq_nonneg _))
  have he' : iteratedFDeriv ℝ n G (magnify h p) =
      iteratedFDeriv ℝ n F (zoom h a c p) := by
    rw [zoom_eq];exact iteratedFDeriv_comp_add_left _ _ _
  rw [he',Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [mul_left_comm]
  apply mul_le_of_le_one_right (norm_nonneg _)
  have hp := hh.1
  have hu : 1 ≤ h⁻¹ := (one_le_inv₀ hh.1).mpr hh.2
  have he2 : h^2 * (h⁻¹)^2 = 1 := by rw [← mul_pow,mul_inv_cancel₀ hp.ne',one_pow]
  exact (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (magnify_norm hh) n).trans
      (pow_le_pow_right₀ hu hn)) (sq_nonneg h)).trans_eq he2

def datum (p : Plane) := taper p.1 * 200
theorem datum_smooth : ContDiff ℝ ∞ datum := by unfold datum;fun_prop

def Piece (F : Data → ℝ) (f : Plane → ℝ) (p : Plane) :=
  ∃ h ∈ Ioc (0:ℝ) 1, ∃ a c : Plane, ‖zoom h a c p‖ ≤ 4 ∧
    f =ᶠ[𝓝 p] datum + h^2 • (F ∘ zoom h a c)

theorem norm_frame (hp : p ∈ frame) : ‖p‖ ≤ 2 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
  exact ⟨⟨hp.1.1,hp.2.1⟩,hp.1.2,hp.2.2⟩

theorem piece_bound (hF : ContDiff ℝ ∞ F) (hn : n ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Plane → ℝ) (p : Plane), p ∈ frame → Piece F f p →
      ‖iteratedFDeriv ℝ n f p‖ ≤ C := by
  have hn' : (n : WithTop ℕ∞) ≤ ∞ := by norm_cast;exact le_top
  obtain ⟨M,hM⟩ := frame_compact.exists_bound_of_continuousOn
    (datum_smooth.continuous_iteratedFDeriv hn').continuousOn
  obtain ⟨N,hN⟩ := (isCompact_closedBall (0 : Data) 4).exists_bound_of_continuousOn
    (hF.continuous_iteratedFDeriv hn').continuousOn
  refine ⟨max 0 (M+N),le_max_left ..,?_⟩
  rintro f p hp ⟨h,hh,a,c,hs,he⟩
  have ht : ContDiff ℝ ∞ (h^2 • (F ∘ zoom h a c)) :=
    contDiff_const.smul (hF.comp (zoom_smooth h a c))
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,
    iteratedFDeriv_add_apply (datum_smooth.contDiffAt.of_le hn') (ht.contDiffAt.of_le hn')]
  exact (norm_add_le _ _).trans ((add_le_add (hM p hp)
    ((scaled_norm hF hh hn p a c).trans (hN _ (by simpa [Metric.mem_closedBall] using hs)))).trans
      (le_max_right ..))

theorem make_piece {f : Plane → ℝ} (hp : p ∈ frame) (hh : h ∈ Ioc (0:ℝ) 1)
    (ha : ‖a‖ ≤ 1) (hc : ‖p-c‖ ≤ 4*h)
    (he : ∀ᶠ q in 𝓝 p, f q = datum q + h^2 * F (zoom h a c q)) :
    Piece F f p := by
  refine ⟨h,hh,a,c,?_,he⟩
  change max ‖a‖ (max ‖p‖ ‖h⁻¹ • (p-c)‖) ≤ 4
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh.1),max_le_iff,max_le_iff,
    inv_mul_le_iff₀ hh.1]
  exact ⟨by linarith,by linarith [norm_frame hp],by linarith⟩

theorem plane_norm (p : Plane) (z : ℂ) : ‖p-xy z‖ ≤ ‖xy.symm p-z‖ :=
  max_le (Complex.abs_re_le_norm (xy.symm p-z)) (Complex.abs_im_le_norm (xy.symm p-z))

end Water.Precision
