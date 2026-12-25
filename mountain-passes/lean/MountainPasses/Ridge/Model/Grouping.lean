import MountainPasses.Ridge.Model.Intervals

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {w : ℝ → ℝ}

variable {t : ℝ} {a : ℂ}

variable {u : Fin (n+1)}

/-- Reading the tree in leaf order. Gap j separates j and j+1.
A cut exactly at height t includes a merger at t. -/
def together (b : Fin n → ℝ) (t : ℝ) (i u : Fin (n+1)) : Prop :=
  ∀ j : Fin n, (i.val ≤ j.val ∧ j.val < u.val) ∨ (u.val ≤ j.val ∧ j.val < i.val) → t ≤ b j

theorem together_iff : together b t i u ↔ clear b t (peak i) (peak u) := by
  have he (l : Fin (n+1)) (j : Fin n) : peak l ≤ gap j ↔ l.val ≤ j.val :=
    le_iff_lt_or_eq.trans (by rw [peak_left,or_iff_left
      (show peak l ≠ gap j from fun h => mark_ne l j (congrArg Complex.ofReal h))])
  have hh (j : Fin n) (l : Fin (n+1)) : gap j ≤ peak l ↔ j.val < l.val :=
    le_iff_lt_or_eq.trans (by rw [peak_right,or_iff_left
      (show gap j ≠ peak l from fun h => mark_ne l j (congrArg Complex.ofReal h.symm))])
  simp only [together,clear,mem_uIcc,he,hh]

theorem pull_join {T : ℂ ≃ₜ ℂ} {g : ℂ → ℝ} (h : JoinedIn (high g t) (T z) (T a)) :
    JoinedIn (high (g ∘ T) t) z a := by
  have hu := h.map T.symm.continuous
  rw [T.symm_apply_apply,T.symm_apply_apply] at hu
  apply hu.mono
  rintro _ ⟨x,hx,rfl⟩
  change t ≤ g (T (T.symm x))
  rwa [T.apply_symm_apply]

namespace Plan
variable (m : Plan w b)

theorem joined (ht : t ≤ 1) (hz : z ∈ high m.F t) (ha : a ∈ high m.F t)
    (h : clear b t (m.warp z).re (m.warp a).re) : JoinedIn (high m.F t) z a :=
  pull_join (T := m.warp) (blank_join m.low ht hz ha h)

theorem component_iff (ht : t ≤ 1) (hz : z ∈ high m.F t) :
    a ∈ connectedComponentIn (high m.F t) z ↔
      a ∈ high m.F t ∧ clear b t (m.warp z).re (m.warp a).re := by
  constructor
  · intro ha
    refine ⟨connectedComponentIn_subset _ _ ha,?_⟩
    have hs : m.warp '' connectedComponentIn (high m.F t) z ⊆ high (blank b) t := by
      rintro _ ⟨y,hy,rfl⟩
      exact connectedComponentIn_subset (high m.F t) z hy
    exact blank_barrier m.low (isPreconnected_connectedComponentIn.image m.warp
      m.warp.continuous.continuousOn) hs (mem_image_of_mem _ (mem_connectedComponentIn hz))
      (mem_image_of_mem _ ha)
  rintro ⟨ha,h⟩
  exact (joined_component (m.joined ht hz ha h)).1

theorem path_connected (ht : t ≤ 1) (hz : z ∈ high m.F t) :
    IsPathConnected (connectedComponentIn (high m.F t) z) := by
  refine ⟨z,mem_connectedComponentIn hz,fun a ha => ?_⟩
  obtain ⟨h1,h2⟩ := (m.component_iff ht hz).mp ha
  exact (joined_component (m.joined ht hz h1 h2)).2

theorem peak_high (ht : t ≤ 1) (i : Fin (n+1)) : (peak i:ℂ) ∈ high m.F t :=
  ht.trans_eq (m.peak_value i).symm

theorem has_peak (ht : t ≤ 1) (hz : z ∈ high m.F t) :
    ∃ i : Fin (n+1), (peak i:ℂ) ∈ connectedComponentIn (high m.F t) z := by
  obtain ⟨i,hi⟩ := clear_peak ((show t ≤ blank b (m.warp z) from hz).trans
    (blank_le_spine m.low _))
  refine ⟨i,(m.component_iff ht hz).mpr ⟨m.peak_high ht i,?_⟩⟩
  rw [m.warp_peak,Complex.ofReal_re]; exact hi

theorem peak_iff (ht : t ≤ 1) (i u : Fin (n+1)) :
    (peak u:ℂ) ∈ connectedComponentIn (high m.F t) (peak i) ↔ together b t i u := by
  rw [m.component_iff ht (m.peak_high ht i),m.warp_peak,m.warp_peak,
    Complex.ofReal_re,Complex.ofReal_re,and_iff_right (m.peak_high ht u),together_iff]

theorem warp_ratio (hj : z ∈ ball (gap j:ℂ) (3*m.r)) (hne : z.re ≠ gap j) :
    ∃ c : ℝ, 0 < c ∧ (m.warp z).re - gap j = c*(z.re-gap j) := by
  have hn : z ≠ gap j := fun h => hne (by rw [h,Complex.ofReal_re])
  let a := √(Sector.ratio (U w) m.c (m.chart j z))
  have hp : 0 < a := sqrt_pos.mpr (Sector.ratio_pos m.fit (m.chart_ne j hn))
  have hr := m.room.pos
  refine ⟨m.r*a*m.r⁻¹,by positivity,?_⟩
  rw [m.warp_local hj,turn_apply,Sector.move]
  change ((gap j:ℂ)+m.r • (a • m.chart j z)).re - _ = _
  rw [m.chart_apply,Complex.add_re,Complex.ofReal_re,Complex.smul_re,Complex.smul_re,
    Complex.smul_re,Complex.sub_re,Complex.ofReal_re,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

theorem warp_lane (hi : z ∈ lane i) : m.warp z ∈ lane i := by
  rcases m.cases_at z with ⟨k,hk⟩|h
  · change z.re ∈ ridge i at hi
    intro j
    by_cases hj : j = k
    · subst j
      obtain ⟨c,hc,he⟩ := m.warp_ratio hk (ridge_gap hi _)

      constructor
      · intro hl
        exact sub_pos.mp (he.symm ▸ mul_pos hc (sub_pos.mpr ((hi k).1 hl)))
      intro hl
      exact sub_neg.mp (he.symm ▸ mul_neg_of_pos_of_neg hc (sub_neg.mpr ((hi k).2 hl)))
    have h1 := abs_lt.mp ((real_distance z (gap k)).trans_lt (mem_ball.mp hk))
    have h2 := abs_lt.mp ((real_distance (m.warp z) (gap k)).trans_lt (mem_ball.mp (m.warp_inside hk)))
    have hn : dx n ≤ |gap j-gap k| := pin_dist k (.inr j) (by simpa using hj)
    have hd := le_abs.mp hn
    constructor
    · intro hl

      rcases hd with hd|hd <;> linarith [h1.1,h1.2,h2.1,h2.2,m.room.small,(hi j).1 hl]
    intro hl

    rcases hd with hd|hd <;> linarith [h1.1,h1.2,h2.1,h2.2,m.room.small,(hi j).2 hl]
  rw [m.warp_outside (fun j => (h j).le)]
  exact hi

theorem lane_iff (ht : t ≤ 1) (hz : z ∈ high m.F t) (hi : z ∈ lane i) :
    a ∈ connectedComponentIn (high m.F t) z ↔
    a ∈ connectedComponentIn (high m.F t) (peak i) := by
  have hh : (peak i:ℂ) ∈ connectedComponentIn (high m.F t) z := by
    rw [m.component_iff ht hz,m.warp_peak,Complex.ofReal_re]
    exact ⟨m.peak_high ht i,clear_lane b t (m.warp_lane hi)⟩
  rw [connectedComponentIn_eq hh]

theorem gap_join (j : Fin n) :
    (gap j:ℂ) ∈ connectedComponentIn (high m.F (b j)) (peak j.castSucc) ∧
    (gap j:ℂ) ∈ connectedComponentIn (high m.F (b j)) (peak j.succ) := by
  have ht : b j ≤ 1 := by linarith [(m.low j).2]
  have hs : (gap j:ℂ) ∈ high m.F (b j) := (m.gap_value j).ge
  constructor
  · rw [m.component_iff ht (m.peak_high ht _),m.warp_peak,m.warp_gap,
      Complex.ofReal_re,Complex.ofReal_re]
    refine ⟨hs,fun k hk => ?_⟩
    rw [uIcc_of_le (peak_left.mpr (show j.castSucc.val ≤ j.val from le_rfl)).le] at hk
    have hl : j ≤ k := le_of_not_gt (fun h => hk.1.not_gt (peak_right.mpr h))
    rw [le_antisymm hl ((gap_strict n).le_iff_le.mp hk.2)]
  rw [m.component_iff ht (m.peak_high ht _),m.warp_peak,m.warp_gap,
    Complex.ofReal_re,Complex.ofReal_re]
  refine ⟨hs,fun k hk => ?_⟩
  rw [uIcc_of_ge (peak_right.mpr (show j.val < j.succ.val by simp)).le] at hk
  have hl : k ≤ j := le_of_not_gt (fun h => hk.2.not_gt (peak_left.mpr (by simp;omega)))
  rw [le_antisymm hl ((gap_strict n).le_iff_le.mp hk.1)]

end Plan
end MountainPasses.Ridge
