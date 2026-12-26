import Water.FirstLine

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


theorem resolve_lit (hk : 128 ≤ k) {U : Set ℝ}
    (hc : ∀ u ∈ U, |location u k⁻¹| < 1/16)
    (hn : ∀ u ∈ U, ∀ v ∈ U, u < v → unequal u v k ∧ 2*(0:ℝ) ≠ total u v k) :
    InjOn (tap k) U := by
  have avoid (u : ℝ) (hu : u ∈ U) (v : ℝ) (hv : v ∈ U) (h : u < v)
      (he : tap k u = tap k v) : False := by
    obtain ⟨h₁,h₂⟩ := hn u hu v hv h
    rcases abs_eq_abs.mp (folded hk (hc u hu) he) with h|h
    · exact h₁ h
    apply h₂
    rw [total,h];ring
  intro u hu v hv he
  exact le_antisymm (le_of_not_gt fun h => avoid _ hv _ hu h he.symm)
    (le_of_not_gt fun h => avoid _ hu _ hv h he)

def alike (u v : ℝ) : Prop := u = v ∨ (199/2 < u ∧ 199/2 < v)

/-- For an arbitrarily thin prescribed strip, two heights on the
straight centreline recover either the exact dial or the fact that
no continuous crossing exists. -/
theorem tap_pair (M : ℝ) :
    ∃ k > M, ∀ z : ℝ, ∃ j > M, ∀ u ∈ Icc (97:ℝ) 100, ∀ v ∈ Icc (97:ℝ) 100,
      tap k u = z → tap k v = z → tap j u = tap j v → alike u v := by
  obtain ⟨k,hm,hk,h₁,h₂,hs⟩ := choose_turn M
  refine ⟨k,hm,fun z => ?_⟩
  have hf := lit_finite hk z (finite_centres hk h₁ (by linarith [hs.1]))
  obtain ⟨j,hj,hc,hn⟩ := second_row hf (fun _ h => h.1)
    (tendsto_const_nhds (x := (0:ℝ))) (max 128 M)
  obtain ⟨hb,ha⟩ := max_lt_iff.mp hj
  have hi := resolve_lit hb.le hc hn
  refine ⟨j,ha,?_⟩
  intro u hu v hv he he' he''
  by_cases h : 199/2 < u ∧ 199/2 < v
  · exact Or.inr h
  left
  push_neg at h
  rcases le_or_gt u (199/2) with h'|h'
  · have hu' := central h' hk h₂ hs
    have hv' := folded hk hu' (he.trans he'.symm)
    exact hi ⟨hu,he,hu'⟩ ⟨hv,he',hv' ▸ hu'⟩ he''
  have hv' := central (h h') hk h₂ hs
  have hu' := folded hk hv' (he'.trans he.symm)
  exact hi ⟨hu,he,hu' ▸ hv'⟩ ⟨hv,he',hv'⟩ he''


theorem alike.correct (h : alike u v) (C F D J : Prop) :
    answers (landscape u) C F D J ↔ answers (landscape v) C F D J := by
  rcases h with rfl|⟨hu,hv⟩
  · rfl
  have ht := Calibrate.certified.1.2
  have h₁ : ¬ u ≤ Echo.cutoff := by linarith
  have h₂ : ¬ v ≤ Echo.cutoff := by linarith
  simp [answers,continuous_case,finite_case,budget_case,together_case,
    hu.not_ge,hv.not_ge,hu.not_gt,hv.not_gt,h₁,h₂]

def choose_dial (k j z w : ℝ) : ℝ := by
  classical
  exact if h : ∃ u ∈ Icc (97:ℝ) 100, tap k u = z ∧ tap j u = w then h.choose else 99

theorem line_position (hd : 0 < d) (hk : max 128 d⁻¹ < k) :
    k⁻¹ ∈ Ioo (0:ℝ) d ∧ (k⁻¹,0) ∈ frame := by
  have hp := (max_lt_iff.mp hk).1
  have h₁ : 0 < k := by linarith
  have h₂ : 0 < k⁻¹ := inv_pos.mpr h₁
  have h₃ : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact ⟨⟨h₂,(inv_lt_comm₀ h₁ hd).mpr (max_lt_iff.mp hk).2⟩,
    ⟨⟨by linarith,by norm_num⟩,⟨by linarith,by norm_num⟩⟩⟩

/-- At most two further spot heights on a fixed straight line are
enough on every changed frame after any single discrepancy has been
located. The second point can use the first reply. -/
theorem two_anywhere (p : Plane) (hp : 0 < p.1) :
    ∃ x ∈ Ioo (0:ℝ) (p.1/2), (x,0) ∈ frame ∧ ∃ y : ℝ → ℝ,
      (∀ z, y z ∈ Ioo (0:ℝ) (p.1/2) ∧ (y z,0) ∈ frame) ∧
      ∃ read : ℝ → ℝ → ℝ, ∀ t : ℝ, film t p ≠ reference p →
        let z := film t (x,0)
        let w := film t (y z,0)
        alike (Compass.index t) (read z w) ∧
        ∀ C F D J : Prop, answers (film t) C F D J ↔ answers (landscape (read z w)) C F D J := by
  have hd := half_pos hp
  obtain ⟨k,hk,he⟩ := tap_pair (max 128 (p.1/2)⁻¹)
  obtain ⟨hx,hi⟩ := line_position hd hk
  choose j hj hf using he
  refine ⟨k⁻¹,hx,hi,fun z => (j z)⁻¹,fun z => line_position hd (hj z),
    fun z w => choose_dial k (j z) z w,?_⟩
  intro t ht z w
  have ht' := (changed ht).2
  have h₁ : tap k (Compass.index t) = z :=
    (full (p := (k⁻¹,0)) (hx.2.trans ht') (hd.trans ht')).symm
  have h₂ : tap (j z) (Compass.index t) = w :=
    (full (p := ((j z)⁻¹,0)) ((line_position hd (hj z)).1.2.trans ht') (hd.trans ht')).symm
  have hh : alike (Compass.index t) (choose_dial k (j z) z w) := by
    unfold choose_dial
    split
    next h =>
      obtain ⟨hu,hx',hy⟩ := h.choose_spec
      exact hf z _ (index_range t) _ hu h₁ hx' (h₂.trans hy.symm)
    next h => exact (h ⟨_,index_range t,h₁,h₂⟩).elim
  exact ⟨hh,fun C F D J => (classification _ _ _ _ _).trans (hh.correct C F D J)⟩

end Water.Track
