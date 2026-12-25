import MountainPasses.Ridge.Weights.VeilLaw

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

theorem ae_away (x : ℝ) : ∀ᵐ z : ℂ, z.re ≠ x := by
  have hm : MeasurableSet (({x} : Set ℝ) ×ˢ (univ : Set ℝ)) :=
    (measurableSet_singleton x).prod MeasurableSet.univ
  have he := Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet
  rw [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul] at he
  rw [ae_iff]
  refine measure_mono_null ?_ he
  exact fun z hz => ⟨not_not.mp hz,mem_univ _⟩

open scoped Pointwise in
theorem scale_test {r : ℝ} (hr : 0 < r) (u : ℂ → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ z, u (r⁻¹ • z)) = ENNReal.ofReal (r^2) * ∫⁻ z, u z := by
  let l := fun z : ℂ => r⁻¹ • z
  have hl : Measurable l := (continuous_const.smul continuous_id).measurable
  have h : (volume : Measure ℂ).map l = ENNReal.ofReal (r^2) • volume := by
    ext s hs
    have he : l ⁻¹' s = r • s := by
      ext z
      constructor
      · exact fun hz => ⟨l z,hz,smul_inv_smul₀ hr.ne' z⟩
      rintro ⟨y,hy,rfl⟩
      change r⁻¹ • r • y ∈ s
      rwa [inv_smul_smul₀ hr.ne']
    rw [Measure.map_apply hl hs,he,Measure.addHaar_smul_of_nonneg volume hr.le,
      Complex.finrank_real_complex,Measure.smul_apply,smul_eq_mul]
  rw [← lintegral_map hu hl,h,lintegral_smul_measure,smul_eq_mul]

theorem Plan.chart_test (m : Plan w b) (j : Fin n) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g (m.chart j z)) = ENNReal.ofReal (m.r^2) * ∫⁻ z, g z :=
  (lintegral_sub_right_eq_self (μ := volume) (fun z : ℂ => g (m.r⁻¹ • z)) (gap j:ℂ)).trans
    (scale_test m.room.pos g hg)

def mirror (j : Fin n) (z : ℂ) := 2*(gap j:ℂ)-z

theorem mirror_test (j : Fin n) (v : ℂ → ℝ≥0∞) :
    (∫⁻ z, v (mirror j z)) = ∫⁻ z, v z := by
  simp only [mirror,sub_eq_add_neg]
  rw [lintegral_neg_eq_self (fun z => v (2*(gap j:ℂ)+z)),lintegral_add_left_eq_self]

theorem mirror_re (j : Fin n) (z) : (mirror j z).re = 2*gap j-z.re := by
  simp [mirror,two_mul]

theorem mirror_chart (m : Plan w b) (j : Fin n) (z) : m.chart j (mirror j z) = -m.chart j z := by
  rw [m.chart_apply,mirror,m.chart_apply,show 2*(gap j:ℂ)-z-(gap j:ℂ) = -(z-(gap j:ℂ)) by
    rw [two_mul];abel,smul_neg]

theorem near_left {r : ℝ} (h : Room b r) (j : Fin n) (hl : gap j-r < x) (hx : x < gap j) :
    x ∈ ridge j.castSucc := by
  intro k
  constructor
  · intro ht
    have hh := loc_gap (n := n) (show 2*k.val+1 < 2*j.val+1 from by simp [Fin.coe_castSucc] at ht;omega)
    change gap k + dx n ≤ gap j at hh
    linarith [h.small,h.pos]
  intro ht
  exact hx.trans_le ((gap_strict n).monotone (show j ≤ k from ht))

theorem near_right {r : ℝ} (h : Room b r) (j : Fin n) (hl : gap j < x) (hx : x < gap j+r) :
    x ∈ ridge j.succ := by
  intro k
  constructor
  · intro ht
    exact lt_of_le_of_lt ((gap_strict n).monotone (show k ≤ j from by simp only [Fin.val_succ] at ht; omega)) hl
  intro ht
  have hh := loc_gap (n := n) (show 2*j.val+1 < 2*k.val+1 from by simp only [Fin.val_succ] at ht; omega)
  change gap j+dx n ≤ gap k at hh
  linarith [h.small,h.pos]

def cutShare (j : Fin n) (i : Fin (n+1)) : ℝ :=
  if i = j.castSucc ∨ i = j.succ then 1/2 else 0

theorem share_nn (j : Fin n) (i : Fin (n+1)) : 0 ≤ cutShare j i := by
  unfold cutShare;split <;> norm_num

theorem Plan.near_lanes (m : Plan w b) (j : Fin n) (hz : ‖m.chart j z‖ < 1)
    (hx : z.re ≠ gap j) :
    z ∈ lane j.castSucc ∧ mirror j z ∈ lane j.succ ∨
    z ∈ lane j.succ ∧ mirror j z ∈ lane j.castSucc := by
  rw [m.chart_norm,div_lt_one m.room.pos] at hz
  have hu := abs_lt.mp ((real_distance z (gap j)).trans_lt hz)
  rcases lt_or_gt_of_ne hx with ht|ht
  · exact Or.inl ⟨near_left m.room j (by linarith [hu.1]) ht,
      near_right m.room j (by rw [mirror_re];linarith) (by rw [mirror_re];linarith [hu.1])⟩
  exact Or.inr ⟨near_right m.room j ht (by linarith [hu.2]),
    near_left m.room j (by rw [mirror_re];linarith [hu.2]) (by rw [mirror_re];linarith)⟩

theorem double_share (j : Fin n) (i : Fin (n+1)) (v : ℝ≥0∞) :
    (if i = j.castSucc then v else 0) + (if i = j.succ then v else 0) =
    (2*ENNReal.ofReal (cutShare j i))*v := by
  have hd : j.castSucc ≠ j.succ := fun h => by
    have hh := congrArg Fin.val h; simp at hh
  have he : 2*ENNReal.ofReal (1/2) = 1 := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  simp at he
  by_cases h1 : i = j.castSucc
  · subst i; simp [hd,cutShare,he]
  by_cases h2 : i = j.succ
  · subst i;simp [hd.symm,cutShare,he]
  simp [h1,h2,cutShare]

theorem shares {v : ℂ → ℝ≥0∞} (hv : Measurable v) (m : Plan w b) (j : Fin n)
    (he : ∀ z, v (mirror j z) = v z) (ho : ∀ z, v z ≠ 0 → ‖m.chart j z‖ < 1) (i : Fin (n+1)) :
    (∫⁻ z in lane i, v z) = ENNReal.ofReal (cutShare j i) * ∫⁻ z, v z := by
  let P := (lane i).indicator v
  have hp : Measurable P := hv.indicator (lane_open i).measurableSet
  have hu (z : ℂ) (k : Fin (n+1)) (hk : z ∈ lane k) : P z = if i = k then v z else 0 := by
    by_cases h : i = k
    · subst k
      rw [if_pos rfl]; exact indicator_of_mem hk _
    rw [if_neg h]
    exact indicator_of_notMem (show z ∉ lane i from fun hn => h (ridge_unique hn hk)) v
  have hi : (fun z => P z + P (mirror j z)) =ᵐ[volume]
      fun z => (2*ENNReal.ofReal (cutShare j i))*v z := by
    filter_upwards [ae_away (gap j)] with z hz
    by_cases h0 : v z = 0
    · simp [P,indicator,h0,he]
    rcases m.near_lanes j (ho z h0) hz with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [hu z _ h1,hu _ _ h2,he,double_share]
    rw [hu z _ h1,hu _ _ h2,he,add_comm,double_share]
  apply (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp
  rw [← lintegral_indicator (lane_open i).measurableSet]
  have ht := lintegral_congr_ae hi
  rw [lintegral_add_left hp,mirror_test,← two_mul,lintegral_const_mul _ hv,mul_assoc] at ht
  exact ht

end MountainPasses.Ridge
