import Water.Counts

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Water.Detour
open Paired Paired.Sard

variable {K J : Set Plane} {p q r : Plane} {s t d e a b c : ℝ} {f : Plane → ℝ}

open Classical
variable {g : ℝ → ℝ} {A : Finset ℝ} {C : ℝ}

/-- A second visit to a line must pay one unit from the intervening ground. -/
def Pays (g : ℝ → ℝ) (a : ℝ) (r : ℝ → ℝ≥0∞) :=
  ∀ x ∈ strip, ∀ y ∈ strip, a ≤ g x → a ≤ g y → x < y →
    (∃ z ∈ Ioo x y, g z < a) → 1 ≤ ∫⁻ z in Ioo x y, r z

theorem pack {r : ℝ → ℝ≥0∞} (hr : Pays g a r) (h : Separated g a A) :
    ∀ b : ℝ, (∀ z ∈ A, b ≤ z) →
    (A.card : ℝ≥0∞) ≤ 1 + ∫⁻ z in strip ∩ Ici b, r z := by
  induction A using Finset.induction_on_min with
  | h0 => simp
  | step x A ha ih =>
    intro b hb
    have hn : x ∉ A := fun h => (ha _ h).false
    rw [Finset.card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    by_cases he : A.Nonempty
    · let y := A.min' he
      have hy : y ∈ A := A.min'_mem he
      have hi : ∀ z ∈ A, y ≤ z := fun z hz => A.min'_le z hz
      have hi' (z) (hz : z ∈ A) : z ∈ insert x A := Finset.mem_insert_of_mem hz
      have hx := Finset.mem_insert_self x A
      have hX := h.on x hx
      have hY := h.on y (hi' y hy)
      have hs : Separated g a A :=
        ⟨fun z hz => h.on z (hi' z hz),fun z hz w hw => h.gap z (hi' z hz) w (hi' w hw)⟩
      have h1 := ih hs y hi
      have h2 := hr x hX.1 y hY.1 hX.2 hY.2 (ha y hy) (h.gap x hx y (hi' y hy) (ha y hy))
      have hd : Disjoint (strip ∩ Ici y) (Ioo x y) :=
        disjoint_left.mpr fun _ hz hw => hw.2.not_ge hz.2
      have hu : strip ∩ Ici y ∪ Ioo x y ⊆ strip ∩ Ici b := by
        rintro z (hz|hz)
        · exact ⟨hz.1,(hb _ (hi' y hy)).trans hz.2⟩
        · exact ⟨⟨hX.1.1.trans hz.1.le,hz.2.le.trans hY.1.2⟩,(hb _ hx).trans hz.1.le⟩
      apply (add_le_add h1 h2).trans
      rw [add_assoc,← lintegral_union measurableSet_Ioo hd]
      exact add_le_add le_rfl (lintegral_mono_set hu)
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp

theorem packed {r : ℝ → ℝ≥0∞} (hr : Pays g a r) (h : Separated g a A) :
    (A.card : ℝ≥0∞) ≤ 1 + ∫⁻ z in strip, r z := by
  exact (pack hr h (-2) (fun _ hz => (h.on _ hz).1.1)).trans
    (add_le_add le_rfl (lintegral_mono_set inter_subset_left))


/-- The derivative along this line changes at rate at most L. -/
structure Controlled (L : ℝ) (g : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ g
  lip : ∀ x ∈ strip, ∀ y ∈ strip, |deriv g x - deriv g y| ≤ L * |x-y|

def price (C a h : ℝ) : ℝ≥0∞ := ENNReal.ofReal (C / Real.sqrt (a-h))

theorem valley (h : Continuous g) (hx : a ≤ g s) (hy : a ≤ g t)
    (hw : ∃ z ∈ Ioo s t, g z < a) :
    ∃ l m, s ≤ l ∧ l < m ∧ m < t ∧ deriv g m = 0 ∧ a ≤ g l ∧
      ∀ z ∈ Ioo l m, g z < a := by
  obtain ⟨z,hz,ha⟩ := hw
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc s t).Nonempty from ⟨z,hz.1.le,hz.2.le⟩) h.continuousOn
  have hd : g m < a := lt_of_le_of_lt (hmin (show z ∈ Icc s t from ⟨hz.1.le,hz.2.le⟩)) ha
  have h₁ := hm.1.lt_of_ne fun e => hd.not_ge (e ▸ hx)
  have h₂ := hm.2.lt_of_ne fun e => hd.not_ge (e.symm ▸ hy)
  have hs : IsCompact (Icc s m ∩ {x | a ≤ g x}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const h)
  obtain ⟨l,hl,hmax⟩ := hs.exists_isMaxOn ⟨s,⟨le_rfl,h₁.le⟩,hx⟩ continuousOn_id
  have he : a ≤ g l := hl.2
  refine ⟨l,m,hl.1.1,hl.1.2.lt_of_ne (fun e => hd.not_ge (e ▸ he)),h₂,
    (hmin.isLocalMin (Icc_mem_nhds h₁ h₂)).deriv_eq_zero,he,?_⟩
  intro w hw
  by_contra! hi
  exact hw.1.not_ge (hmax (show w ∈ Icc s m ∩ {x | a ≤ g x}
    from ⟨⟨hl.1.1.trans hw.1.le,hw.2.le⟩,hi⟩))

theorem basin (hc : 0 < C) (h : Controlled (C^2) g) (hs : s ∈ strip) (ht : t ∈ strip)
    (hx : a ≤ g s) (hd : deriv g t = 0) (hb : s < t)
    (hz : b ∈ Ioo s t) (ha : g b < a) :
    ENNReal.ofReal (1/(t-s)) ≤ price C a (g b) := by
  have hc' (z) (hz' : z ∈ Icc s t) : ‖deriv g z‖ ≤ C^2 * (t-s) := by
    have hn := h.lip z ⟨hs.1.trans hz'.1,hz'.2.trans ht.2⟩ t ht
    rw [hd,sub_zero,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hz'.2)] at hn
    rw [Real.norm_eq_abs]
    exact hn.trans (mul_le_mul_of_nonneg_left (by linarith [hz'.1]) (sq_nonneg C))
  have hq := (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => h.diff z) hc' (show b ∈ Icc s t from ⟨hz.1.le,hz.2.le⟩) (left_mem_Icc.mpr hb.le)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm s,abs_of_pos (sub_pos.mpr hz.1)] at hq
  have hw := sub_pos.mpr hb
  have hh : a-g b ≤ (C*(t-s))^2 := by
    calc a-g b ≤ g s-g b := by linarith
         _ ≤ C^2 * (t-s)*(b-s) := (le_abs_self _).trans hq
         _ ≤ C^2 * (t-s)*(t-s) := mul_le_mul_of_nonneg_left (by linarith [hz.2]) (by positivity)
         _ = _ := by ring
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_iff₀ hw (Real.sqrt_pos.mpr (sub_pos.mpr ha))).mpr
  rw [one_mul]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,hh⟩


theorem charge (hc : 0 < C) (h : Controlled (C^2) g) :
    Pays g a (fun z => price C a (g z)) := by
  intro x hx y hy hX hY _ hw
  obtain ⟨l,m,hl,hlt,hm,hd,ha,hb⟩ := valley h.diff.continuous hX hY hw
  have hu : l ∈ strip := ⟨hx.1.trans hl,hlt.le.trans (hm.le.trans hy.2)⟩
  have hv : m ∈ strip := ⟨hu.1.trans hlt.le,hm.le.trans hy.2⟩
  have h1 : (1:ℝ≥0∞) = ∫⁻ _z in Ioo l m, ENNReal.ofReal (1/(m-l)) := by
    have hh := sub_pos.mpr hlt
    rw [setLIntegral_const,Real.volume_Ioo,← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ hh.ne',ENNReal.ofReal_one]
  rw [h1]
  apply le_trans _ (lintegral_mono_set (Ioo_subset_Ioo hl hm.le))
  exact setLIntegral_mono' measurableSet_Ioo fun z hz => basin hc h hu hv ha hd hlt hz (hb z hz)

theorem bill (hc : 0 < C) (h : ∀ x ∈ strip, Controlled (C^2) (fun y => f (x,y))) :
    account f a (fun x => 1 + ∫⁻ y in strip, price C a (f (x,y))) :=
  fun x hx _ ha => packed (charge hc (h x hx)) ha

end Water.Detour
