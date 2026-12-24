import MountainPasses.Twin

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient

namespace MountainPasses


/-- A homeomorphism between open neighbourhoods, with the exact quadratic
normal form. The source neighbourhood stays in the interior of the disc. -/
def OrdinarySaddle (f : ℂ → ℝ) (a : ℂ) : Prop :=
  ∃ U V : Set ℂ, IsOpen U ∧ a ∈ U ∧ U ⊆ inside ∧ IsOpen V ∧ (0:ℂ) ∈ V ∧
    ∃ e : U ≃ₜ V, (∀ z : U, z.val = a → (e z).val = 0) ∧
      ∀ z : U, f z = f a + (e z).val.re ^ 2 - (e z).val.im ^ 2

namespace Twin


/-- Odd square-root coordinate for an even, locally increasing potential. -/
def axis (g : ℝ → ℝ) (x : ℝ) := √(g (max x 0)) - √(g (max (-x) 0))

@[simp] theorem axis_zero (g : ℝ → ℝ) : axis g 0 = 0 := by simp [axis]

theorem axis_posSide {g : ℝ → ℝ} (hg : g 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    axis g x = √(g x) := by simp [axis, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx),hg]

theorem axis_negSide {g : ℝ → ℝ} (hg : g 0 = 0) {x : ℝ} (hx : x ≤ 0) :
    axis g x = -√(g (-x)) := by simp [axis, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx),hg]

theorem axisChart {g : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hc : Continuous g) (he : ∀ x, g (-x) = g x) (hg : g 0 = 0)
    (hm : StrictMonoOn g (Icc 0 p)) :
    ∃ V : Set ℝ, IsOpen V ∧ (0:ℝ) ∈ V ∧
      ∃ e : Ioo (-p) p ≃ₜ V, (∀ x, x.val = 0 → (e x).val = 0) ∧
        ∀ x, (e x).val ^ 2 = g x := by
  have h0 : (0:ℝ) ∈ Icc 0 p := ⟨le_rfl,hp.le⟩
  have hg' : ∀ {x}, x ∈ Icc (0:ℝ) p → 0 ≤ g x := fun {_} hx =>
    hg ▸ hm.monotoneOn h0 hx hx.1
  have hs : StrictMonoOn (fun t => √(g t)) (Icc 0 p) :=
    fun _ ha _ hb hab => Real.sqrt_lt_sqrt (hg' ha) (hm ha hb hab)
  have hneg : ∀ {x}, -p ≤ x → x ≤ 0 → -x ∈ Icc (0:ℝ) p :=
    fun {_} hx h => ⟨neg_nonneg.mpr h,neg_le.mp hx⟩
  have ha : StrictMonoOn (axis g) (Icc (-p) p) := by
    intro x hx y hy hxy
    rcases le_or_gt 0 x with hx'|hx'
    · rw [axis_posSide hg hx', axis_posSide hg (hx'.trans hxy.le)]
      exact hs ⟨hx',hx.2⟩ ⟨hx'.trans hxy.le,hy.2⟩ hxy
    rcases le_or_gt y 0 with hy'|hy'
    · rw [axis_negSide hg hx'.le,axis_negSide hg hy']
      exact neg_lt_neg (hs (hneg hy.1 hy') (hneg hx.1 hx'.le) (neg_lt_neg hxy))
    rw [axis_negSide hg hx'.le,axis_posSide hg hy'.le]
    have ht := hm h0 ⟨hy'.le,hy.2⟩ hy'
    rw [hg] at ht
    exact lt_of_le_of_lt (neg_nonpos.mpr (Real.sqrt_nonneg _)) (Real.sqrt_pos.mpr ht)
  have hac : Continuous (axis g) :=
    (hc.comp (continuous_id.max continuous_const)).sqrt.sub
      (hc.comp (continuous_id.neg.max continuous_const)).sqrt
  have hle : -p ≤ p := by linarith
  have him := Subset.antisymm ha.image_Ioo_subset (intermediate_value_Ioo hle hac.continuousOn)
  let e := ((StrictMonoOn.orderIso _ _ (ha.mono Ioo_subset_Icc_self)).trans
      (OrderIso.setCongr _ _ him)).toHomeomorph
  refine ⟨_,isOpen_Ioo,?_,e,?_,?_⟩
  · rw [← him]
    exact ⟨0,⟨neg_lt_zero.mpr hp,hp⟩,axis_zero g⟩
  · intro x hx
    change axis g x = 0
    rw [hx,axis_zero]
  · intro x
    change axis g x ^ 2 = g x
    rcases le_total 0 x.val with hx|hx
    · rw [axis_posSide hg hx,Real.sq_sqrt (hg' ⟨hx,x.property.2.le⟩)]
    · rw [axis_negSide hg hx,neg_sq, Real.sq_sqrt (hg' (hneg x.property.1.le hx)),he]

def rect (s t : Set ℝ) := {z : ℂ | z.re ∈ s ∧ z.im ∈ t}

def rectEquiv (s t : Set ℝ) : rect s t ≃ₜ s × t :=
  let H := Complex.equivRealProdCLM.toHomeomorph
  let h : rect s t ≃ₜ (s ×ˢ t : Set (ℝ × ℝ)) :=
    H.subtype (p := (· ∈ rect s t)) (q := (· ∈ s ×ˢ t)) fun _ => Iff.rfl
  h.trans (Homeomorph.Set.prod s t)

theorem rectOpen {s t : Set ℝ} (hs : IsOpen s) (ht : IsOpen t) :
    IsOpen (rect s t) :=
  (hs.preimage Complex.continuous_re).inter (ht.preimage Complex.continuous_im)

theorem saddle {ω : ℝ → ℝ} (h : Modulus ω) : OrdinarySaddle (terrain ω) 0 := by
  obtain ⟨hp,hp'⟩ := peak_spec h
  have hp2 := h.primitive_sq (Ioo_subset_Icc_self hp)
  have hem : StrictMonoOn (evenU ω) (Icc 0 (peak ω)) := by
    intro a ha b hb hab
    have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1,ha.2.trans hp.2.le⟩
    have hb' : b ∈ Icc (0:ℝ) 1 := ⟨hb.1,hb.2.trans hp.2.le⟩
    rw [h.even_eq (abs_le.mpr ⟨by linarith [ha.1],ha'.2⟩),
      h.even_eq (abs_le.mpr ⟨by linarith [hb.1],hb'.2⟩),
      abs_of_nonneg ha.1,abs_of_nonneg hb.1]
    exact h.primitive_strict ha' hb' hab
  have hm : MapsTo (evenU ω) (Icc 0 (peak ω)) (Icc 0 (1/8)) := by
    intro a ha
    have he := hem.monotoneOn
    have hmin := he (left_mem_Icc.mpr hp.1.le) ha ha.1
    have hmax := he ha (right_mem_Icc.mpr hp.1.le) ha.2
    rw [evenU_zero] at hmin
    rw [h.even_eq (show |peak ω| ≤ 1 by rw [abs_of_pos hp.1]; exact hp.2.le),
      abs_of_pos hp.1, hp'] at hmax
    exact ⟨hmin,hmax⟩
  have hq : Continuous q := continuous_id.sub (continuous_const.mul (continuous_id.pow 2))
  obtain ⟨V,hV,hV0,ex,ex0,ex2⟩ := axisChart hp.1 (hq.comp h.even_c1.continuous)
    (fun x => congrArg q (evenU_neg ω x)) (by norm_num [q]) (q_strict.comp hem hm)
  obtain ⟨W,hW,hW0,ey,ey0,ey2⟩ := axisChart hp.1 h.even_c1.continuous
    (evenU_neg ω) (evenU_zero ω) hem
  let S := Ioo (-peak ω) (peak ω)
  let e := ((rectEquiv S S).trans (ex.prodCongr ey)).trans (rectEquiv V W).symm
  have h0 : (0:ℝ) ∈ S := ⟨neg_lt_zero.mpr hp.1,hp.1⟩
  refine ⟨rect S S,rect V W,rectOpen isOpen_Ioo isOpen_Ioo,⟨h0,h0⟩,
    ?_,rectOpen hV hW,⟨hV0,hW0⟩,e,?_,?_⟩
  · intro z hz
    have hx : |z.re| < peak ω := abs_lt.mpr hz.1
    have hy : |z.im| < peak ω := abs_lt.mpr hz.2
    have hn := Complex.sq_norm z
    rw [Complex.normSq_apply] at hn
    simp only [inside,mem_ball,dist_zero_right]
    nlinarith [sq_lt_sq.mpr (hx.trans_le (le_abs_self _)),
      sq_lt_sq.mpr (hy.trans_le (le_abs_self _))]
  · intro z hz
    apply Complex.ext
    · exact ex0 ⟨z.val.re,z.property.1⟩ (congrArg Complex.re hz)
    · exact ey0 ⟨z.val.im,z.property.2⟩ (congrArg Complex.im hz)
  · intro z
    rw [terrain_zero, zero_add]
    exact congrArg₂ (· - ·) (ex2 ⟨z.val.re,z.property.1⟩).symm
      (ey2 ⟨z.val.im,z.property.2⟩).symm

end Twin
end MountainPasses
