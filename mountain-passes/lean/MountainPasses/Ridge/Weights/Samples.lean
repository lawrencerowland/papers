import MountainPasses.Ridge.Weights.GapArea

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {w : ℝ → ℝ}

variable {t : ℝ} {a : ℂ}

variable {u : Fin (n+1)}

variable {G : ℂ → ℝ} {A : Set ℂ} {p q : ℂ → ℝ} {d e : ℝ → ℝ}

def start := 17/20*base
def stop := 9/10*base
def zone := Icc start 1
theorem start_pos : 0 < start := by norm_num [start,base]
theorem start_lt : start < stop := by norm_num [start,stop,base]
theorem stop_lt : stop < base := by norm_num [stop,base]

namespace Plan

variable (m : Plan w b)

theorem collar (hz : m.F z ≤ stop ∨ base*(1-‖z‖^2) ≤ stop) :
    m.F z = base*(1-‖z‖^2) := by
  rcases le_or_gt (1/128) (‖z‖^2) with h|h
  · exact m.outside h
  have hh : stop < base*(1-‖z‖^2) := by unfold stop base;linarith
  have hi : m.F z ≤ stop := hz.resolve_right hh.not_ge
  rcases m.cases_at z with ⟨j,hj⟩|he
  · have hn := near_small m.room (m.warp_inside hj)
    have hl := (blank_base m.low (m.warp z)).trans hi
    unfold stop base at hl
    nlinarith [norm_nonneg (m.warp z)]
  rw [(m.elsewhere he).eq_of_nhds] at hi
  exact False.elim (hh.not_ge ((blank_base m.low z).trans hi))

theorem high_compact (ht : 0 ≤ t) : IsCompact (high m.F t) :=
  disc_compact.of_isClosed_subset (isClosed_le continuous_const m.cont)
    fun z hz => (m.nonnegative z).mp (ht.trans hz)

theorem high_small (hz : start ≤ m.F z) : ‖z‖ < 1/2 := by
  by_contra! hn
  rw [m.outside (by nlinarith)] at hz
  unfold start base at hz
  nlinarith

theorem sample (z : ℂ) : ∃ k : Sample m.F n, 0 < k.wt z := by
  by_cases h : ∀ v : Mark n, z ≠ mark v
  · exact m.regular_sample h
  push_neg at h
  obtain ⟨v,rfl⟩ := h
  rcases v with i|j
  · obtain ⟨k,hk,_⟩ := cap_sample m i
    exact ⟨k,hk⟩
  exact m.saddle_sample j

theorem baseline :
    ∃ k : Sample m.F n, ∀ z ∈ high m.F start, 0 < k.wt z := by
  let V := fun k : Sample m.F n => {z | 0 < k.wt z}
  obtain ⟨s,hs⟩ := (m.high_compact start_pos.le).elim_finite_subcover V
    (fun k => isOpen_lt continuous_const k.smooth.continuous)
    (fun z _ => mem_iUnion.mpr (m.sample z))
  exact ⟨Sample.sum m.cont s id,fun z hz =>
    Finset.sum_pos' (fun k _ => k.nonneg z) (by obtain ⟨a,ha,hh⟩ := mem_iUnion₂.mp (hs hz); exact ⟨a,ha,hh⟩)⟩

theorem regular_point (i : Fin (n+1)) (ht : t ∈ Ico start 1) :
    ∃ z ∈ lane i, m.F z = t ∧ ∀ v : Mark n, z ≠ mark v := by
  let L := fun y : ℝ => (peak i:ℂ) + y • Complex.I
  have hc : Continuous (m.F ∘ L) := m.cont.comp (by unfold L;fun_prop)
  have h0 : m.F (L 0) = 1 := by simp [L,m.peak_value]
  have he (y : ℝ) : (L y).im = y := by simp [L]
  have hn : 1 ≤ ‖L 1‖ := by simpa [he] using Complex.abs_im_le_norm (L 1)
  have h1 : m.F (L 1) ≤ 0 := by
    rw [m.outside (by nlinarith)]
    exact mul_nonpos_of_nonneg_of_nonpos base_pos.le (by nlinarith)
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show t ∈ Icc (m.F (L 1)) (m.F (L 0)) from
      ⟨h1.trans (start_pos.le.trans ht.1),ht.2.le.trans_eq h0.symm⟩)
  refine ⟨L y,?_,hy',?_⟩
  · change (L y).re ∈ ridge i
    simpa [L] using peak_mem i
  intro v hv
  have hz : y = 0 := by rw [← he y,hv,mark,Complex.ofReal_im]
  change m.F (L y) = t at hy'
  rw [hz,h0] at hy'
  exact ht.2.ne hy'.symm

theorem available (i : Fin (n+1)) (ht : t ∈ zone) :
    ∃ k : {k : Sample m.F n // k.ForLeaf i}, 0 < k.val.den i t := by
  rcases ht.2.eq_or_lt with h|h
  · obtain ⟨k,_,hk,hp⟩ := cap_sample m i
    exact ⟨⟨k,hk⟩,h.symm ▸ hp⟩
  obtain ⟨z,hz,he,hr⟩ := m.regular_point i (show t ∈ Ico start 1 from ⟨ht.1,h⟩)
  obtain ⟨k,_,hk,hp⟩ := Window.one_strip m.cont m.top
    (m.off_critical (z := z) fun j => hr (.inr j)) hz (mt (m.critical z).mp (not_exists.mpr hr))
  exact ⟨⟨k,hk⟩,he ▸ hp⟩

theorem supply (i : Fin (n+1)) :
    ∃ k : Sample m.F n, k.ForLeaf i ∧ ∀ t ∈ zone, 0 < k.den i t := by
  let V := fun k : {k : Sample m.F n // k.ForLeaf i} => {t | 0 < k.val.den i t}
  obtain ⟨s,hs⟩ := (show IsCompact zone from isCompact_Icc).elim_finite_subcover V
    (fun k => isOpen_lt continuous_const (k.val.den_sm i).continuous)
    (fun t ht => mem_iUnion.mpr (m.available i ht))
  exact ⟨Sample.sum m.cont s Subtype.val,Sample.ForLeaf.sum m.cont s (fun k _ => k.property),
    fun t ht => Finset.sum_pos' (fun k _ => k.val.den_nn i t) (by obtain ⟨a,ha,hh⟩ := mem_iUnion₂.mp (hs ht); exact ⟨a,ha,hh⟩)⟩

end Plan

structure Supplies (m : Plan w b) where
  ground : Sample m.F n
  positive : ∀ z ∈ high m.F start, 0 < ground.wt z
  extra : Fin (n+1) → Sample m.F n
  off : ∀ i, (extra i).ForLeaf i
  full : ∀ i, ∀ t ∈ zone, 0 < (extra i).den i t

theorem supplies (m : Plan w b) : Nonempty (Supplies m) := by
  obtain ⟨k,hk⟩ := m.baseline
  choose f hf hg using m.supply
  exact ⟨k,hk,f,hf,hg⟩

end MountainPasses.Ridge
