import Detours.Blocks

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour

/-- A window around one height. The middle is included. -/
def band (s r : ℝ) := Icc (s-r) (s+r)

theorem in_band {s r z : ℝ} : z ∈ band s r ↔ |z-s| ≤ r := by
  rw [band,mem_Icc,abs_le]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

def radius (M : ℝ) (k n : ℕ) : ℝ := M * (4 * (1/2:ℝ)^n)^k

def tax (b : ℝ) (n : ℕ) (t h : ℝ) : ℝ≥0∞ :=
  (band t b).indicator (fun _ => (2:ℝ≥0∞)^n) h

def toll (M : ℝ) (k : ℕ) (t h : ℝ) : ℝ≥0∞ :=
  ∑' n, tax (radius M k n) n t h

theorem tax_meas (b : ℝ) (n : ℕ) : Measurable (Function.uncurry (tax b n)) := by
  change Measurable ({p : ℝ × ℝ | p.2 ∈ band p.1 b}.indicator (fun _ => (2:ℝ≥0∞)^n))
  exact measurable_const.indicator
    ((measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add measurable_const)))

theorem toll_meas (M : ℝ) (k : ℕ) : Measurable (Function.uncurry (toll M k)) :=
  Measurable.ennreal_tsum (fun n => tax_meas _ n)

theorem toll_one (M : ℝ) (k : ℕ) (a : ℝ) : Measurable (toll M k a) :=
  (toll_meas M k).comp (measurable_const.prodMk measurable_id)

variable {M a d : ℝ} {k : ℕ} {g : ℝ → ℝ} {f : Plane → ℝ}

theorem funds (hm : 0 < M) (hh : FlatOn g k M a) :
    Funds g k a (fun z => toll M k a (g z)) := by
  intro l hl r hr hlt hcon
  have hw := sub_pos.mpr hlt
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one
    (show 0 < (r-l)/4 by positivity) (by linarith [hl.1,hr.2])
    (by norm_num : 0 < (1/2:ℝ)) (by norm_num)
  have h1 : 1 ≤ (2:ℝ)^n * (r-l) := by
    rw [pow_succ,one_div,inv_pow] at hlo
    have h2 : 1/(2:ℝ)^n ≤ r-l := by rw [one_div]; linarith
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp h2
  have h2 : 1 ≤ ∫⁻ _z in Ioo l r, (2:ℝ≥0∞)^n := by
    have ht := ENNReal.ofReal_le_ofReal h1
    rw [setLIntegral_const,Real.volume_Ioo]
    simpa only [ENNReal.ofReal_one,ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^n),
      ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ)),ENNReal.ofReal_ofNat] using ht
  refine h2.trans (setLIntegral_mono' measurableSet_Ioo ?_)
  intro z hz
  have hb : g z ∈ band a (radius M k n) := by
    apply in_band.mpr
    exact (hh l hl r hr hlt hcon z ⟨hz.1.le,hz.2.le⟩).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le (by linarith) k) hm.le)
  apply le_trans _ (ENNReal.le_tsum (f := fun i => tax (radius M k i) i a (g z)) n)
  simp only [tax,indicator_of_mem hb,le_refl]

theorem row_bill (hf : Continuous f) (hm : 0 < M) (hk : 0 < k)
    (h : ∀ x ∈ strip, FlatOn (fun y => f (x,y)) k M a) :
    account f a (fun x => k * (1 + ∫⁻ y in strip, toll M k a (f (x,y)))) :=
  fun x hx _ ha => count_set (hf.comp (continuous_const.prodMk continuous_id)) hk
    (funds hm (h x hx)) ha

def Grid (f : Plane → ℝ) (k : ℕ) (M : ℝ) :=
  (∀ x ∈ strip, ∀ a, FlatOn (fun y => f (x,y)) k M a) ∧
  (∀ x ∈ strip, ∀ a, FlatOn (fun y => f (y,x)) k M a)

theorem raise (h : FlatOn g k M a) {N : ℝ} (hn : M ≤ N) : FlatOn g k N a :=
  fun l hl r hr ht hh z hz => (h l hl r hr ht hh z hz).trans
    (mul_le_mul_of_nonneg_right hn (pow_nonneg (sub_nonneg.mpr ht.le) _))

theorem grid_exists (hf : ContDiff ℝ ∞ f) (hk : 0 < k) :
    ∃ M : ℝ, 0 < M ∧ Grid f k M := by
  obtain _|n := k
  · omega
  obtain ⟨M,hM,h⟩ := uniform_contact n f hf
  obtain ⟨N,_,h'⟩ := uniform_contact n (other f) (hf.comp (contDiff_snd.prodMk contDiff_fst))
  exact ⟨max M N,hM.trans_le (le_max_left _ _), fun x hx a => raise (h _ hx a) (le_max_left _ _),
    fun x hx a => raise (h' _ hx a) (le_max_right _ _)⟩

theorem scan (hf : Continuous f) (hm : 0 < M) (hk : 0 < k) (h : Grid f k M)
    (T : Trip (dry f a) P Q d) (hle : LeastTime f a d) :
    ENNReal.ofReal d ≤ (k : ℝ≥0∞) * (8 + 2 * ∫⁻ z, toll M k a z ∂Measure.map f ground) := by
  have hh := from_accounts T hle
    (row_bill hf hm hk fun x hx => h.1 x hx a)
    (row_bill (f := other f) (hf.comp (continuous_snd.prodMk continuous_fst)) hm hk
      fun x hx => h.2 x hx a)
  rw [lintegral_const_mul' _ _ (by simp),lintegral_const_mul' _ _ (by simp),
    lintegral_add_left (measurable_const (a := (1:ℝ≥0∞))),
    lintegral_add_left (measurable_const (a := (1:ℝ≥0∞))),first_visit] at hh
  simp only [other] at hh
  have hi := (toll_one M k a).comp hf.measurable
  rw [lintegral_map (toll_one M k a) hf.measurable, product]
  rw [← lintegral_prod (fun p => toll M k a (f p)) hi.aemeasurable,
      ← lintegral_prod_symm (fun p => toll M k a (f p)) hi.aemeasurable] at hh
  convert hh using 1
  ring
end Detours
