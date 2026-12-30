import Missing.Template

/-! The adjustable hillside has two summits and one fixed crossing.
Vertical sections have at most two points at any positive height. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff
namespace Missing
open Paired.Sard Paired.Layout Metric
namespace Single
variable {x y z m t : ℝ} {p : Plane}

open TwoSummits

theorem rim (m t : ℝ) (hp : p ∉ Sard.inner) : hill m t p = 0 := by
  have h : 2 ≤ |p.1| ∨ 2 ≤ |p.2| := by
    by_contra! hn
    exact hp ⟨abs_lt.mp hn.1,abs_lt.mp hn.2⟩
  rcases h with h|h
  · rw [hill,flank_zero t h,zero_mul,zero_mul,zero_mul]
  rw [hill,flank_zero t h,mul_zero,zero_mul,zero_mul]

theorem positive (hm : m ∈ Ioo (0:ℝ) 800) (t : ℝ) (hp : p ∈ Sard.inner) :
    0 < hill m t p :=
  mul_pos (mul_pos (mul_pos (flank_pos t hp.1) (flank_pos t hp.2))
    (hm.1.trans_le (spine_min hm _))) (exp_pos _)

theorem below (hm : m ∈ Ioo (0:ℝ) 800) (t x y : ℝ) :
    hill m t (x,y) ≤ spine m x := by
  have h1 := hm.1.trans_le (spine_min hm x)
  have h2 := mul_le_one₀ (flank_le t x) (flank_nonneg t y) (flank_le t y)
  refine (mul_le_of_le_one_right (mul_nonneg
    (mul_nonneg (flank_nonneg t x) (flank_nonneg t y)) h1.le) (fall_le t x y)).trans ?_
  exact mul_le_of_le_one_left h1.le h2

theorem rise (hm : m ∈ Ioo (0:ℝ) 800) (t : ℝ) (hp : (x,y) ∈ Sard.inner)
    (h : y < z ∧ z ≤ track x ∨ track x ≤ z ∧ z < y) :
    hill m t (x,y) < hill m t (x,z) := by
  have ht := abs_le.mp (track_abs x)
  have htape : flank t y ≤ flank t z := by
    by_cases hh : |z| ≤ 1
    · rw [flank_full t hh]
      exact flank_le t _
    apply flank_mono
    rcases lt_abs.mp (not_le.mp hh) with h₁|h₁
    · rw [abs_of_pos (by linarith : 0 < z)]
      rcases h with h|h <;> linarith [h.2,ht.2,le_abs_self y]
    rw [abs_of_neg (by linarith : z < 0)]
    rcases h with h|h <;> linarith [h.1,ht.1,neg_le_abs y]
  have hf : fall t x y < fall t x z := by
    apply exp_strictMono
    apply mul_lt_mul_of_pos_left _ (exp_pos _)
    rw [neg_lt_neg_iff]
    rcases h with h|h
    · nlinarith [h.1,h.2]
    nlinarith [h.1,h.2]
  have hn := hm.1.trans_le (spine_min hm x)
  have he := mul_lt_mul_of_pos_left hf
    (mul_pos (mul_pos (flank_pos t hp.1) (flank_pos t hp.2)) hn)
  exact he.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htape
      (flank_nonneg t _)) hn.le) (exp_pos _).le)

private theorem no_right {g : ℝ → ℝ} (h : IsLocalMax g x) (hx : x < y)
    (hr : ∀ w ∈ Ioo x y, g x < g w) : False := by
  have he : ∀ᶠ w in 𝓝[>] x, g w ≤ g x :=
    (show ∀ᶠ w in 𝓝 x, g w ≤ g x from h).filter_mono nhdsWithin_le_nhds
  obtain ⟨w,hw,hh⟩ := (he.and (Ioo_mem_nhdsGT hx)).exists
  exact (hr w hh).not_ge hw

private theorem no_left {g : ℝ → ℝ} (h : IsLocalMax g x) (hx : y < x)
    (hr : ∀ w ∈ Ioo y x, g x < g w) : False := by
  have he : ∀ᶠ w in 𝓝[<] x, g w ≤ g x :=
    (show ∀ᶠ w in 𝓝 x, g w ≤ g x from h).filter_mono nhdsWithin_le_nhds
  obtain ⟨w,hw,hh⟩ := (he.and (Ioo_mem_nhdsLT hx)).exists
  exact (hr w hh).not_ge hw

def top (m t x : ℝ) := flank t x * spine m x

private theorem rail_peak (hm : m ∈ Ioo (0:ℝ) 800) (hx : x ∈ Ioo (-2:ℝ) 2)
    (hx' : 0 ≤ x) (hl : IsLocalMax (top m t) x) : x = 1 := by
  rcases lt_trichotomy x 1 with hh | hh | hh
  · exfalso
    refine no_right hl hh ?_
    intro w hw
    have hy : |w| ≤ 1 := by rw [abs_of_nonneg (hx'.trans hw.1.le)]; exact hw.2.le
    have hv : |x| < |w| := by rw [abs_of_nonneg hx',abs_of_nonneg (hx'.trans hw.1.le)]; exact hw.1
    rw [top,top,flank_full t (hv.le.trans hy),flank_full t hy,one_mul,one_mul]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (crown_rise hv hy) (sub_pos.mpr hm.2)) _
  · exact hh
  exfalso
  refine no_left hl hh ?_
  intro w hw
  have hy : 1 ≤ |w| := hw.1.le.trans (le_abs_self _)
  have hv : |w| < |x| := by
    rw [abs_of_nonneg hx',abs_of_pos (by linarith [hw.1] : 0 < w)]
    exact hw.2
  have hs : spine m x < spine m w :=
    add_lt_add_left (mul_lt_mul_of_pos_left (crown_drop hv hy) (sub_pos.mpr hm.2)) _
  exact (mul_lt_mul_of_pos_left hs (flank_pos t hx)).trans_le
    (mul_le_mul_of_nonneg_right (flank_mono t hv.le) (hm.1.trans_le (spine_min hm w)).le)

theorem summit (m t : ℝ) (hx : |x| = 1) : hill m t (x,track x) = 800 := by
  have he : x^2 = 1 := by rw [← sq_abs,hx,one_pow]
  rw [on_spine,flank_full t hx.le,one_mul,spine,crown,he]
  ring

theorem left_peak (m t : ℝ) : hill m t (-1,-1) = 800 := by
  simpa only [track_left] using summit m t (by norm_num : |(-1:ℝ)| = 1)
theorem right_peak (m t : ℝ) : hill m t (1,1) = 800 := by
  simpa only [track_right] using summit m t (by norm_num : |(1:ℝ)| = 1)

theorem maxima (hm : m ∈ Ioo (0:ℝ) 800) (t : ℝ) (hp : p ∈ frame) :
    IsLocalMaxOn (hill m t) frame p ↔ p = (-1,-1) ∨ p = (1,1) := by
  constructor
  · intro hlm
    have hi : p ∈ Sard.inner := by
      by_contra hn
      have hmove {u t : ℝ} (hu : u ∈ strip) (ht : t ∈ Ioo (0:ℝ) 1) :
          (1-t)*u ∈ Ioo (-2:ℝ) 2 := by
        constructor <;> linarith [mul_le_mul_of_nonneg_left hu.1 (sub_nonneg.mpr ht.2.le),
          mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr ht.2.le),ht.1]
      have hx : p.1 ∈ strip := ⟨hp.1.1,hp.2.1⟩
      have hy : p.2 ∈ strip := ⟨hp.1.2,hp.2.2⟩
      obtain ⟨u,ht,hb⟩ := nearby hlm (fun t => ((1-t)*p.1,(1-t)*p.2))
        (by fun_prop) (by simp) (fun _ hu => inner_sub ⟨hmove hx hu,hmove hy hu⟩)
      rw [rim m t hn] at hb
      exact (positive hm t (p := ((1-u)*p.1,(1-u)*p.2)) ⟨hmove hx ht,hmove hy ht⟩).not_ge hb
    have hl := hlm.isLocalMax (mem_of_superset (inner_open.mem_nhds hi) inner_sub)
    obtain ⟨x,y⟩ := p
    have he : y = track x := by
      let vert := fun z : ℝ => (x,z)
      have hl' : IsLocalMax (hill m t ∘ vert) y :=
        IsLocalMax.comp_continuous (g := vert) (b := y) hl
          (continuous_const.prodMk continuous_id).continuousAt
      rcases lt_trichotomy y (track x) with h|h|h
      · exact (no_right hl' h (fun z hz => rise hm t hi (Or.inl ⟨hz.1,hz.2.le⟩))).elim
      · exact h
      exact (no_left hl' h (fun z hz => rise hm t hi (Or.inr ⟨hz.1.le,hz.2⟩))).elim
    subst y
    have hx : x ∈ Ioo (-2:ℝ) 2 := hi.1
    have hrail : IsLocalMax (top m t) x := by
      have ha := IsLocalMax.comp_continuous (g := fun a => (a,track a)) (b := x) hl
        (continuous_id.prodMk track_smooth.continuous).continuousAt
      rw [show hill m t ∘ (fun a => (a,track a)) = top m t from funext (on_spine m t)] at ha
      exact ha
    rcases le_total 0 x with h|h
    · right
      rw [rail_peak hm hx h hrail,track_right]
    left
    have hneg : IsLocalMax (top m t) (-x) := by
      have ha := IsLocalMax.comp_continuous (f := top m t) (g := Neg.neg) (b := -x)
        (by rwa [neg_neg]) continuous_neg.continuousAt
      rwa [show top m t ∘ Neg.neg = top m t from
        funext fun y => by simp [top,flank,spine,crown]] at ha
    have ha := rail_peak hm (show -x ∈ Ioo (-2:ℝ) 2 by
      constructor <;> linarith [hx.1,hx.2]) (neg_nonneg.mpr h) hneg
    rw [show x = -1 by linarith,track_left]
  intro hh
  have he : hill m t p = 800 := by
    rcases hh with rfl|rfl
    · exact left_peak m t
    exact right_peak m t
  exact Eventually.of_forall (fun q => ((below hm t q.1 q.2).trans
    (spine_max hm q.1)).trans_eq he.symm)

theorem admissible (hm : m ∈ Ioo (0:ℝ) 800) (t : ℝ) : Admissible (hill m t) :=
  ⟨smooth m t,fun _ _ => rim m t,fun _ => positive hm t,left_peak m t,right_peak m t,
    fun _ => maxima hm t⟩

theorem pass (hm : m ∈ Ioo (0:ℝ) 800) (t : ℝ) : bestPass (hill m t) = m := by
  apply greatest_pass
  intro r
  constructor
  · rintro ⟨X,Y,hw,hh⟩
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc
      (by norm_num : (-1:ℝ) ≤ 1) hw.1
      (show (0:ℝ) ∈ Icc (X (-1)) (X 1) by rw [hw.2.2.1,hw.2.2.2.2.1]; norm_num)
    have hl := hh u hu
    rw [he] at hl
    exact hl.trans ((below hm t 0 _).trans (by simp [spine,crown]))
  intro hr
  refine ⟨id,track,along_track,?_⟩
  intro x hx
  rw [id_eq,on_spine,flank_full t (abs_le.mpr hx),one_mul]
  exact hr.trans (spine_min hm x)

end Single
end Missing
