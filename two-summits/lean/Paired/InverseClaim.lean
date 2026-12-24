import Paired.Conventions
/-! The real-exponent, small-scale formulation of the covering estimate,
and the main theorem in those terms. -/
noncomputable section
open Set Real MeasureTheory
namespace Paired

def UpperBoxZero (S : Set ℝ) :=
  ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r ≤ δ → ∃ A : Finset ℝ, (A.card : ℝ) ≤ C*r^(-α) ∧
      ∀ x ∈ S, ∃ a ∈ A, x ∈ Icc a (a+r)

theorem box_equivalence (S : Set ℝ) : BoxZero S ↔ UpperBoxZero S := by
  constructor
  · intro h α ha
    obtain ⟨n,hn⟩ := exists_nat_gt α⁻¹
    have hp : 0 < (n : ℝ) := (inv_pos.mpr ha).trans hn
    have hn' : n ≠ 0 := by exact_mod_cast hp.ne'
    obtain ⟨C,hc⟩ := h n
    have hq : 0 < max C 1 := zero_lt_one.trans_le (le_max_right ..)
    refine ⟨(max C 1)^((n:ℝ)⁻¹),by positivity,1,zero_lt_one,?_⟩
    intro r hr hr'
    obtain ⟨A,hA,he⟩ := hc r hr hr'
    refine ⟨A,?_,he⟩
    have h₁ := le_div_iff₀ hr |>.mpr (hA.trans (le_max_left C 1))
    have h₂ := Real.rpow_le_rpow (by positivity) h₁ (inv_pos.mpr hp).le
    rw [Real.pow_rpow_inv_natCast (by positivity) hn',Real.div_rpow hq.le hr.le,div_eq_mul_inv,
      ← Real.rpow_neg hr.le] at h₂
    apply h₂.trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr'
      (neg_le_neg ((inv_le_comm₀ hp ha).mpr hn.le))) (by positivity)
  intro h k
  by_cases hk : k = 0
  · obtain ⟨C,_,δ,hd,hc⟩ := h 1 zero_lt_one
    refine ⟨1,?_⟩
    intro r hr hr'
    obtain ⟨A,_,he⟩ := hc (min r δ) (lt_min hr hd) (min_le_right ..)
    refine ⟨A,by simpa [hk] using hr',?_⟩
    intro x hx
    obtain ⟨a,ha,hx'⟩ := he x hx
    exact ⟨a,ha,Icc_subset_Icc le_rfl (add_le_add_left (min_le_left ..) _) hx'⟩
  have hp : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  obtain ⟨C,hC,δ,hd,hc⟩ := h (k:ℝ)⁻¹ (by positivity)
  obtain ⟨B,_,hb⟩ := hc δ hd le_rfl
  refine ⟨max (C^k) ((B.card:ℝ)^k),?_⟩
  intro r hr hr'
  rcases le_total r δ with hh|hh
  · obtain ⟨A,hA,he⟩ := hc r hr hh
    refine ⟨A,le_trans ?_ (le_max_left ..),he⟩
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA k) hr.le
    rwa [Real.rpow_neg hr.le,mul_pow,inv_pow,Real.rpow_inv_natCast_pow hr.le hk,
      mul_assoc,inv_mul_cancel₀ hr.ne',mul_one] at h₁
  refine ⟨B,le_trans (mul_le_of_le_one_right (by positivity) hr') (le_max_right ..),?_⟩
  intro x hx
  obtain ⟨a,ha,hx'⟩ := hb x hx
  exact ⟨a,ha,Icc_subset_Icc le_rfl (add_le_add_left hh _) hx'⟩

theorem possible_heights :
    (∀ μ, UpperBoxZero (choices μ)) ∧
    (∀ S : Set ℝ, IsCompact S → S.Nonempty → S ⊆ Ioo (0:ℝ) 800 → UpperBoxZero S →
      ∃ μ, Realised S μ) :=
  ⟨fun μ => (box_equivalence _).mp (choices_box μ),
    fun S hc hn hb hs => realise ⟨hc,hn,hb,(box_equivalence S).mpr hs⟩⟩
end Paired
