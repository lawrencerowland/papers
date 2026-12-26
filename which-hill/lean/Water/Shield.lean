import Water.Spiral
import Water.Views

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient ContDiff
namespace Water
namespace Spiral

open Hills (Ray)

/-! Two different observations. A silhouette asks whether a ray hits
the solid anywhere. Depth asks for its first hit. We keep the distinction
because sufficiently elevated observers can measure the hidden heights. -/

def contact (Ω : Set ℂ) (f : ℂ → ℝ) (r : Ray) (t : ℝ) :=
  r.xy t ∈ Ω ∧ 0 ≤ r.height t ∧ r.height t ≤ f (r.xy t)
def seen (Ω : Set ℂ) (f : ℂ → ℝ) (r : Ray) := ∃ t : ℝ, 0 ≤ t ∧ contact Ω f r t
def nearest (Ω : Set ℂ) (f : ℂ → ℝ) (r : Ray) (t : ℝ) :=
  0 ≤ t ∧ contact Ω f r t ∧ ∀ s ∈ Ico (0:ℝ) t, ¬contact Ω f r s

/-- Cameras up to the screen height, far enough away, or with a
shallow ray. Camera position is measured on the map. -/
def shallow (Ω : Set ℂ) (H k : ℝ) (r : Ray) :=
  0 ≤ r.e ∧ (r.e ≤ H ∨ -r.q ≤ k*‖r.v‖ ∨ ∀ z ∈ Ω, r.e ≤ k*‖r.c-z‖)

/-- Every segment from a discrepancy to an outside point visits common
ground with a quantitative surplus in height. -/
structure Shield (Ω : Set ℂ) (H k : ℝ) (f g : ℂ → ℝ) : Prop where
  pos : 0 < k
  cover : ∀ z ∈ Ω, f z ≠ g z → ∀ y ∉ Ω,
    ∃ t ∈ Ioo (0:ℝ) 1, let w := along z y t
                       w ∈ Ω ∧ f w = g w ∧ (1-t)*max (f z) (g z) + t*H ≤ f w ∧
                       max (f z) (g z) + k*‖w-z‖ ≤ f w

structure SameImages (Ω : Set ℂ) (H k : ℝ) (f g : ℂ → ℝ) : Prop where
  silhouettes : ∀ r : Ray, r.c ∉ Ω → (seen Ω f r ↔ seen Ω g r)
  depth : ∀ r : Ray, r.c ∉ Ω → shallow Ω H k r → ∀ t : ℝ,
    nearest Ω f r t ↔ nearest Ω g r t

variable {Ω : Set ℂ} {H k s t a : ℝ} {f g : ℂ → ℝ} {r : Ray} {z : ℂ}

theorem Shield.symm (h : Shield Ω H k f g) : Shield Ω H k g f := by
  refine ⟨h.pos,?_⟩
  intro z hz he y hy
  obtain ⟨a,ha,hw,heq,hh,hk⟩ := h.cover z hz he.symm y hy
  rw [max_comm] at hh hk
  exact ⟨a,ha,hw,heq.symm,hh.trans_eq heq,hk.trans_eq heq⟩

theorem segment (r : Ray) (t s a : ℝ) :
    r.xy (t+a*(s-t)) = along (r.xy t) (r.xy s) a := by
  simp only [Hills.Ray.xy,along,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_sub]
  ring

theorem camera_segment (r : Ray) (t a : ℝ) :
    r.xy ((1-a)*t) = along (r.xy t) r.c a := by
  simp only [Hills.Ray.xy,along,Complex.real_smul,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_sub]
  ring

theorem raysize (r : Ray) (ht : 0 ≤ t) : ‖r.c - r.xy t‖ = t * ‖r.v‖ := by
  rw [norm_sub_rev,Hills.Ray.xy,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht]

theorem Shield.early (h : Shield Ω H k f g) (hc : r.c ∉ Ω)
    (hsh : shallow Ω H k r) (ht : 0 ≤ t)
    (hf : contact Ω f r t) (hg : ¬contact Ω g r t) :
    ∃ s ∈ Ico (0:ℝ) t, contact Ω f r s ∧ contact Ω g r s := by
  obtain ⟨hz,he,hf⟩ := hf
  have ht' : 0 < t := ht.lt_of_ne fun he => hc (by simpa [← he,Hills.Ray.xy] using hz)
  obtain ⟨a,ha,hΩ,heq,hh,hk⟩ := h.cover _ hz
    (fun hfg => hg ⟨hz,he,hf.trans_eq hfg⟩) _ hc
  have h1 : 0 ≤ 1-a := sub_nonneg.mpr ha.2.le
  have h0 : 0 ≤ r.height ((1-a)*t) := by
    rw [r.altitude]
    exact add_nonneg (mul_nonneg h1 he) (mul_nonneg ha.1.le hsh.1)
  have hv : r.height ((1-a)*t) ≤ f (along (r.xy t) r.c a) := by
    rw [r.altitude]
    have ha0 := ha.1.le
    have ht0 := mul_nonneg h1 he
    have hle := hf.trans (le_max_left (f (r.xy t)) (g (r.xy t)))
    rcases hsh.2 with hH|hs|he'
    · exact (add_le_add (mul_le_mul_of_nonneg_left hle h1)
        (mul_le_mul_of_nonneg_left hH ha0)).trans hh
    · rw [along_dist _ _ ha0,raysize _ ht] at hk
      have hx := mul_le_mul_of_nonneg_left hs (mul_nonneg ha0 ht)
      have heq : r.e-r.height t = t*(-r.q) := by unfold Hills.Ray.height;ring
      linarith [congrArg (a*·) heq]
    have hcam := he' _ hz
    rw [along_dist _ _ ha0] at hk
    linarith [mul_le_mul_of_nonneg_left hcam ha0,mul_nonneg ha0 he]
  refine ⟨(1-a)*t,⟨mul_nonneg h1 ht,mul_lt_of_lt_one_left ht' (by linarith [ha.1])⟩,?_⟩
  simp only [contact,camera_segment]
  exact ⟨⟨hΩ,h0,hv⟩,⟨hΩ,h0,hv.trans_eq heq⟩⟩

theorem Shield.near (h : Shield Ω H k f g) (hc : r.c ∉ Ω)
    (hsh : shallow Ω H k r) (hf : nearest Ω f r t) : nearest Ω g r t := by
  obtain ⟨ht,hf,hn⟩ := hf
  refine ⟨ht,?_,?_⟩
  · by_contra no
    obtain ⟨s,hs,hf',_⟩ := h.early hc hsh ht hf no
    exact hn _ hs hf'
  intro s hs hg
  obtain ⟨u,hu,_,hf'⟩ := h.symm.early hc hsh hs.1 hg (hn s hs)
  exact hn u ⟨hu.1,hu.2.trans hs.2⟩ hf'


theorem escape_ray {R : ℝ} (hb : ∀ z ∈ Ω, ‖z‖ ≤ R)
    (hc : r.c ∉ Ω) (ht : 0 ≤ t) (hz : r.xy t ∈ Ω) :
    ∃ s : ℝ, 0 ≤ s ∧ r.xy s ∉ Ω ∧ r.height s ≤ r.height t := by
  rcases le_total 0 r.q with h|h
  · refine ⟨0,le_rfl,by simpa [Hills.Ray.xy] using hc,?_⟩
    unfold Hills.Ray.height
    nlinarith
  have hv : 0 < ‖r.v‖ := norm_pos_iff.mpr (fun he =>
    hc (by simpa [Hills.Ray.xy,he] using hz))
  let d := (R+‖r.xy t‖+1)/‖r.v‖
  have hR := (norm_nonneg _).trans (hb _ hz)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨t+d,by linarith,?_,?_⟩
  · intro h1
    have he : r.xy (t+d)-r.xy t = d • r.v := by
      unfold Hills.Ray.xy
      rw [add_smul]
      abel
    have hh := norm_sub_le (r.xy (t+d)) (r.xy t)
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hd,
      show d*‖r.v‖ = R+‖r.xy t‖+1 from div_mul_cancel₀ _ hv.ne'] at hh
    linarith [hb _ h1]
  unfold Hills.Ray.height
  nlinarith

theorem interpolate {t s a : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (ha : a ∈ Icc (0:ℝ) 1) :
    0 ≤ t+a*(s-t) := by
  linarith [mul_nonneg ha.1 hs,mul_nonneg (sub_nonneg.mpr ha.2) ht]

theorem contact_between (hΩ : Convex ℝ Ω) (hg : ∀ z ∈ Ω, 0 ≤ g z)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hx : r.xy t ∈ Ω) (hy : r.xy s ∈ Ω)
    (he : 0 ≤ r.height t) (hh : r.height s ≤ g (r.xy s)) : seen Ω g r := by
  rcases le_total 0 (r.height s) with h|h
  · exact ⟨s,hs,hy,h,hh⟩
  have hc : Continuous (fun a : ℝ => -r.height (t+a*(s-t))) := by
    unfold Hills.Ray.height;fun_prop
  obtain ⟨a,ha,h0⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Icc (-r.height (t+0*(s-t))) (-r.height (t+1*(s-t))) by
      rw [zero_mul,add_zero,one_mul,add_sub_cancel]
      exact ⟨neg_nonpos.mpr he,neg_nonneg.mpr h⟩)
  have hv : r.xy (t+a*(s-t)) ∈ Ω := by
    rw [segment,along,← Complex.real_smul]
    exact hΩ.add_smul_sub_mem hx hy ha
  have hh' := neg_eq_zero.mp h0
  exact ⟨_,interpolate ht hs ha,hv,hh'.ge,hh'.trans_le (hg _ hv)⟩

/-- Silhouettes agree for arbitrary camera height and direction.
On a descending ray use the *far* screen or cross the base first. -/
theorem Shield.mask {R : ℝ} (h : Shield Ω H k f g)
    (hΩ : Convex ℝ Ω) (hb : ∀ z ∈ Ω, ‖z‖ ≤ R) (hg : ∀ z ∈ Ω, 0 ≤ g z)
    (hc : r.c ∉ Ω) (hf : seen Ω f r) : seen Ω g r := by
  obtain ⟨t,ht,hx,he,hf⟩ := hf
  by_cases hfg : f (r.xy t) = g (r.xy t)
  · exact ⟨t,ht,hx,he,hf.trans_eq hfg⟩
  obtain ⟨s,hs,hy,hdec⟩ := escape_ray hb hc ht hx
  obtain ⟨a,ha,hw,heq,_,hk⟩ := h.cover _ hx hfg _ hy
  have hle := hf.trans (le_max_left (f (r.xy t)) (g (r.xy t)))
  have hle' := hle.trans ((le_add_of_nonneg_right
    (mul_nonneg h.pos.le (norm_nonneg _))).trans hk)
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2.le⟩
  apply contact_between hΩ hg ht (interpolate ht hs ha') hx (by rw [segment];exact hw) he
  rw [segment]
  apply le_trans _ (hle'.trans_eq heq)
  unfold Hills.Ray.height at hdec ⊢
  linarith [mul_le_mul_of_nonneg_left hdec ha.1.le]

theorem Shield.images {R : ℝ} (h : Shield Ω H k f g)
    (hΩ : Convex ℝ Ω) (hb : ∀ z ∈ Ω, ‖z‖ ≤ R)
    (hf : ∀ z ∈ Ω, 0 ≤ f z) (hg : ∀ z ∈ Ω, 0 ≤ g z) : SameImages Ω H k f g :=
  ⟨fun _ hc => ⟨h.mask hΩ hb hg hc,h.symm.mask hΩ hb hf hc⟩,
    fun _ hc hs _ => ⟨h.near hc hs,h.symm.near hc hs⟩⟩


def Safe (Ω : Set ℂ) (H k : ℝ) (f g : ℂ → ℝ) (z : ℂ) :=
  ∀ y ∉ Ω, ∃ t ∈ Ioo (0:ℝ) 1, let w := along z y t; w ∈ Ω ∧ f w = g w ∧ (1-t)*max (f z) (g z) + t*H ≤ f w ∧
                                max (f z) (g z) + k*‖w-z‖ ≤ f w

/-- To check a shield it suffices to check heights on just one
radial segment in the original landscape. -/
theorem Ring.blocks (A : Ring) {v : ℂ} {m H₀ : ℝ}
    (hz : ‖z-A.c‖ < A.p) (hv : ‖v‖ = 1)
    (hc : ∀ w : ℂ, ‖w-A.c‖ ≤ A.q → w ∈ Ω)
    (hk : 0 < k) (hlo : max (f z) (g z) ≤ m)
    (hsight : ∀ y ∉ Ω, ∀ t ∈ Ioo (0:ℝ) 1, ‖along z y t-A.c‖ < A.q →
      (1-t)*m+t*H ≤ H₀)
    (hrail : ∀ w : ℂ, ‖w-A.c‖ ∈ Ioo A.p A.q →
      A.turn w = A.c + (‖w-A.c‖:ℂ)*v →
      f w = g w ∧ H₀ ≤ f w ∧ m + k*(2*A.q) ≤ f w) : Safe Ω H k f g z := by
  intro y hy
  obtain ⟨t,ht,hu,he⟩ := A.screen hz
    (le_of_not_ge fun h => hy (hc _ h)) hv
  obtain ⟨heq,hh,hm⟩ := hrail _ hu he
  refine ⟨t,ht,hc _ hu.2.le,heq,?_,(add_le_add hlo
    (mul_le_mul_of_nonneg_left ?_ hk.le)).trans hm⟩
  · exact (add_le_add (mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr ht.2.le)) le_rfl).trans
      ((hsight y hy t ht hu.2).trans hh)
  have hl := norm_sub_le (along z y t-A.c) (z-A.c)
  rw [sub_sub_sub_cancel_right] at hl
  linarith [hu.2,A.lt]

end Spiral
end Water
