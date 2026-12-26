import Water.Fixed
import MountainPasses.Sharpness

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
namespace Model
open MountainPasses

/-! A folded horizontal slope. Pairing the two signed coordinates with
a unit direction before applying concavity keeps the multiplier exactly one. -/

variable {ω : ℝ → ℝ} {t u a b : ℝ}

def bend (x : ℝ) := 2 * min (max x (-(1/8))) (1/8) - x
def phi (ω : ℝ → ℝ) (x : ℝ) := oddSlope ω (4*x) / 4

theorem bend_mid (ht : |t| ≤ 1/8) : bend t = t := by
  rw [bend,max_eq_left (abs_le.mp ht).1,min_eq_left (abs_le.mp ht).2]
  ring

theorem bend_right (ht : 1/8 ≤ t) : bend t = 1/4-t := by
  rw [bend,max_eq_left (by linarith),min_eq_right ht]
  ring

theorem bend_left (ht : t ≤ -(1/8)) : bend t = -(1/4)-t := by
  rw [bend,max_eq_right ht,min_eq_left (by norm_num)]
  ring

@[simp] theorem bend_neg (t : ℝ) : bend (-t) = -bend t := by
  rcases le_total (1/8) t with ht|ht
  · rw [bend_left (by linarith),bend_right ht]
    ring
  rcases le_total t (-(1/8)) with h|h
  · rw [bend_right (by linarith),bend_left h]
    ring
  have hu := abs_le.mpr ⟨h,ht⟩
  rw [bend_mid (by rwa [abs_neg]),bend_mid hu]

theorem bend_zero_iff : bend t = 0 ↔ t = 0 ∨ t = 1/4 ∨ t = -(1/4) := by
  rcases le_total (1/8) t with ht|ht
  · rw [bend_right ht]
    constructor
    · exact fun h => Or.inr (Or.inl (by linarith))
    rintro (h|h|h) <;> linarith
  rcases le_total t (-(1/8)) with h|h
  · rw [bend_left h]
    constructor
    · exact fun hg => Or.inr (Or.inr (by linarith))
    rintro (hg|hg|hg) <;> linarith
  rw [bend_mid (abs_le.mpr ⟨h,ht⟩)]
  constructor
  · exact Or.inl
  rintro (hg|hg|hg) <;> linarith

theorem bend_dist (t u : ℝ) : |bend t - bend u| ≤ |t-u| := by
  wlog ht : u ≤ t generalizing t u
  · rw [abs_sub_comm,abs_sub_comm t]
    exact this u t (le_of_not_ge ht)
  have hl := abs_min_sub_min_le_max (max t (-(1/8))) (1/8) (max u (-(1/8))) (1/8 : ℝ)
  have hm := abs_max_sub_max_le_abs t u (-(1/8))
  have hh := min_le_min_right (1/8) (max_le_max_right (-(1/8)) ht)
  simp only [sub_self,abs_zero,max_eq_left (abs_nonneg (_ : ℝ))] at hl
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hm ⊢
  unfold bend
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hl).2]

@[simp] theorem phi_neg (ω : ℝ → ℝ) (t : ℝ) : phi ω (-t) = -phi ω t := by
  rw [phi,phi,mul_neg,oddSlope_neg,neg_div]

theorem bend_cont : Continuous bend :=
  (continuous_const.mul ((continuous_id.max continuous_const).min continuous_const)).sub continuous_id

theorem clip_pair (t u : ℝ) : |clip t - clip u| + |clip (-t) - clip (-u)| ≤ |t-u| := by
  wlog ht : u ≤ t generalizing t u
  · rw [abs_sub_comm,abs_sub_comm (clip (-t)),abs_sub_comm t]
    exact this u t (le_of_not_ge ht)
  rcases le_total 0 u with h|h
  · have h0 : clip (-t) = clip (-u) := by
      simp [clip,max_eq_right (neg_nonpos.mpr (h.trans ht)),max_eq_right (neg_nonpos.mpr h)]
    rw [h0,sub_self,abs_zero,add_zero]
    exact clip_dist t u
  rcases le_total t 0 with h'|h'
  · have h0 : clip t = clip u := by
      simp [clip,max_eq_right (ht.trans h'),max_eq_right h']
    rw [h0,sub_self,abs_zero,zero_add]
    exact (clip_dist _ _).trans (by rw [neg_sub_neg,abs_sub_comm])
  have hu : clip u = 0 := by simp [clip,max_eq_right h]
  have hnt : clip (-t) = 0 := by simp [clip,max_eq_right (neg_nonpos.mpr h')]
  rw [hu,hnt,sub_zero,zero_sub,abs_neg,abs_of_nonneg (clip_mem t).1,
    abs_of_nonneg (clip_mem (-u)).1,abs_of_nonneg (sub_nonneg.mpr ht)]
  unfold clip
  rw [max_eq_left h',max_eq_left (neg_nonneg.mpr h)]
  linarith [min_le_left t (1:ℝ),min_le_left (-u) (1:ℝ)]

variable (h : Modulus ω)
include h

theorem phi_cont : Continuous (phi ω) :=
  (h.slope_cont.comp (continuous_const.mul continuous_id)).div_const _

theorem phi_eq (ht : t ∈ Icc (0:ℝ) (1/4)) : phi ω t = ω (4*t)/4 := by
  rw [phi,h.slope_eq ⟨by linarith [ht.1],by linarith [ht.2]⟩]

theorem phi_pos (ht : 0 < t) : 0 < phi ω t := by
  have h0 : clip (-(4*t)) = 0 := by simp [clip,max_eq_right (by linarith : -(4*t) ≤ 0)]
  rw [phi,oddSlope,h0,h.zero,sub_zero]
  exact div_pos (h.pos (lt_min ((mul_pos (by norm_num : (0:ℝ)<4) ht).trans_le
    (le_max_left _ _)) one_pos) (clip_mem _).2) (by norm_num)

theorem phi_zero_iff : phi ω t = 0 ↔ t = 0 := by
  constructor
  · intro he
    rcases lt_trichotomy 0 t with ht|ht|ht
    · exact ((phi_pos h ht).ne' he).elim
    · exact ht.symm
    have hh := phi_pos h (neg_pos.mpr ht)
    rw [phi_neg,he,neg_zero] at hh
    exact (lt_irrefl _ hh).elim
  · rintro rfl
    simp [phi,oddSlope]

theorem midpoint (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (ω a + ω b)/2 ≤ ω ((a+b)/2) := by
  have hc := h.concave.2 ha hb (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (a+b)/2 = 1/2*a + 1/2*b by ring]
  linarith

theorem phi_osc (t u : ℝ) :
    ∃ a ∈ Icc (0:ℝ) 1, a ≤ 2 * |t-u| ∧ |phi ω t - phi ω u| ≤ ω a / 2 := by
  let p := |clip (4*t) - clip (4*u)|
  let n := |clip (-(4*t)) - clip (-(4*u))|
  have hl (v w : ℝ) : |clip v - clip w| ∈ Icc (0:ℝ) 1 := by
    refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
    constructor <;> linarith [(clip_mem v).1,(clip_mem v).2,(clip_mem w).1,(clip_mem w).2]
  have hp : p ∈ Icc (0:ℝ) 1 := hl _ _
  have hn : n ∈ Icc (0:ℝ) 1 := hl _ _
  refine ⟨(p+n)/2,⟨by linarith [hp.1,hn.1],by linarith [hp.2,hn.2]⟩,?_,?_⟩
  · have hle : p+n ≤ |4*t-4*u| := clip_pair _ _
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at hle
    linarith
  have h1 := abs_le.mp (h.osc (clip_mem (4*t)) (clip_mem (4*u)) (le_refl p) hp.2)
  have h2 := abs_le.mp (h.osc (clip_mem (-(4*t))) (clip_mem (-(4*u))) (le_refl n) hn.2)
  rw [abs_le,phi,phi,oddSlope,oddSlope]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,midpoint h hp hn]

omit h in
theorem pair {z v : ℂ} (hv : ‖v‖ = 1) :
    |v.re| * |z.re| + |v.im| * |z.im| ≤ ‖z‖ := by
  have hv' := Complex.sq_norm v
  rw [hv,Complex.normSq_apply] at hv'
  have hz := Complex.sq_norm z
  rw [Complex.normSq_apply] at hz
  have he : (|v.re| * |z.re| + |v.im| * |z.im|)^2 + (|v.im| * |z.re| - |v.re| * |z.im|)^2 =
      (|v.re|^2+|v.im|^2) * (|z.re|^2+|z.im|^2) := by ring
  rw [sq_abs,sq_abs,sq_abs,sq_abs] at he
  have h1 : v.re^2+v.im^2 = 1 := by nlinarith
  have h2 : z.re^2+z.im^2 = ‖z‖^2 := by nlinarith
  rw [h1,h2,one_mul] at he
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg (|v.im| * |z.re| - |v.re| * |z.im|)])
    (norm_nonneg _)

theorem pairing {z v : ℂ} (hv : ‖v‖ = 1) (hz : ‖z‖ ≤ 1)
    {i j : ℝ} (hi : ∃ a ∈ Icc (0:ℝ) 1, a ≤ 2*|z.re| ∧ |i| ≤ ω a/2)
    (hj : ∃ a ∈ Icc (0:ℝ) 1, a ≤ 2*|z.im| ∧ |j| ≤ ω a/2) :
    |i*v.re - j*v.im| ≤ ω ‖z‖ := by
  obtain ⟨a,ha,hax,hai⟩ := hi
  obtain ⟨b,hb,hbx,hbi⟩ := hj
  have hvr : |v.re| ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _,(Complex.abs_re_le_norm v).trans_eq hv⟩
  have hvi : |v.im| ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _,(Complex.abs_im_le_norm v).trans_eq hv⟩
  have hpa : |v.re| * a ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hvr.1 ha.1,mul_le_one₀ hvr.2 ha.1 ha.2⟩
  have hpb : |v.im| * b ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hvi.1 hb.1,mul_le_one₀ hvi.2 hb.1 hb.2⟩
  have hle : (|v.re| * a + |v.im| * b)/2 ≤ ‖z‖ := by
    linarith [mul_le_mul_of_nonneg_left hax hvr.1,mul_le_mul_of_nonneg_left hbx hvi.1,
      pair (z := z) hv]
  have hh := (midpoint h hpa hpb).trans (h.mono
    ⟨by linarith [hpa.1,hpb.1],hle.trans hz⟩ ⟨norm_nonneg _,hz⟩ hle)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul_of_nonneg_right hai hvr.1,mul_le_mul_of_nonneg_right hbi hvi.1,
    lower_scale h hvr ha,lower_scale h hvi hb]

end Model
end Water
