import Water.Six

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

namespace Probe

/-! Exact readings at a uniform grid. The coarse bracket and the contrast
estimate are the only analytical inputs to the refinement. -/

variable {σ F G : ℝ → ℝ} {a b a₀ K H h s t u D B : ℝ} {m n k : ℕ}

theorem round_down (hD : 0 < D) (hu : 0 ≤ u) :
    ∃ k : ℕ, k*D ≤ u ∧ u < k*D + D := by
  refine ⟨⌊u/D⌋₊,(le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg hu hD.le)),?_⟩
  simpa only [add_mul,one_mul] using (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one (u/D))

theorem round_up (hD : 0 < D) (hu : 0 ≤ u) :
    ∃ k : ℕ, u ≤ k*D ∧ k*D < u + D := by
  refine ⟨⌈u/D⌉₊,(div_le_iff₀ hD).mp (Nat.le_ceil _),?_⟩
  have hl := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hu hD.le)) hD
  rwa [add_mul,one_mul,div_mul_cancel₀ _ hD.ne'] at hl

theorem triple_grid (hD : 0 < D) (hn : n*D ≤ k*D) (hm : k*D + n*D ≤ m*D) :
    triple (k*D) (n*D) ⊆ grid m D := by
  have hkn : n ≤ k := Nat.cast_le (α := ℝ) |>.mp (le_of_mul_le_mul_right hn hD)
  have hmk : k+n ≤ m := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add]
    apply le_of_mul_le_mul_right _ hD
    rwa [add_mul]
  intro x hx
  have hk : k ≤ m := le_trans (Nat.le_add_right k n) hmk
  rcases (show x = k*D-n*D ∨ x = k*D ∨ x = k*D+n*D by simpa [triple] using hx) with h|h|h
  · exact ⟨k-n,(Nat.sub_le _ _).trans hk,by rw [Nat.cast_sub hkn,sub_mul]; exact h⟩
  · exact ⟨k,hk,h⟩
  exact ⟨k+n,hmk,by rw [Nat.cast_add,add_mul]; exact h⟩

theorem mesh_at_step (hf : Profile σ F s a K H) (hg : Profile σ G t b K H)
    (hp : 0 < a₀) (ha : a₀ ≤ a) (hb : a₀ ≤ b)
    (hD : 0 < D) (hn : h = n*D) (hd : D ≤ h) (hH : h ≤ H)
    (hst : s ≤ t) (hs : 4*h ≤ s) (ht : t + 4*h ≤ m*D) (hl : t-s ≤ h)
    (hread : ∀ x ∈ grid m D, F x = G x) :
    a₀*(t-s) ≤ 32*K*h*σ (Real.sqrt h) := by
  have hh := hD.trans_le hd
  obtain ⟨i,hi,hi'⟩ := round_down hD (show 0 ≤ s-2*h by linarith)
  obtain ⟨j,hj,hj'⟩ := round_up hD (show 0 ≤ t+2*h by linarith)
  have hl' : triple (i*D) h ⊆ grid m D := by
    rw [hn]; exact triple_grid hD (by linarith) (by linarith)
  have hr' : triple (j*D) h ⊆ grid m D := by
    rw [hn]; exact triple_grid hD (by linarith) (by linarith)
  have hr : ∀ x ∈ grid m D, |F x-G x| ≤ 0 := fun x hx => by simp [hread x hx]
  have hh' := two_triples hf hg hp ha hb hh hH hst
    (x := i*D) (y := j*D) (by linarith) (by linarith) (by linarith) (by linarith)
    (near_of_levels hl' hr) (near_of_levels hr' hr)
  simpa only [mul_zero,zero_add] using hh'

theorem mesh (hf : Profile σ F s a K H) (hg : Profile σ G t b K H)
    (hw : Modulus σ) (hp : 0 < a₀) (ha : a₀ ≤ a) (hb : a₀ ≤ b) (hK : 0 ≤ K)
    (hD : 0 < D) (hd : D ≤ B) (hH : 2*B ≤ H) (hB : 2*B ≤ 1)
    (hsmall : 64*K*σ (Real.sqrt (2*B)) < a₀)
    (hst : s ≤ t) (hs : 8*B ≤ s) (ht : t + 8*B ≤ m*D) (hl : t-s ≤ B)
    (hread : ∀ x ∈ grid m D, F x = G x) :
    a₀*(t-s) ≤ 32*K*D*σ (Real.sqrt D) := by
  have hclose : t-s ≤ D := by
    by_contra! hlarge
    obtain ⟨n,hn,hn'⟩ := round_up hD (sub_nonneg.mpr hst)
    have hu : n*D ≤ 2*B := by linarith
    have hstep := mesh_at_step hf hg hp ha hb hD (n := n) rfl (by linarith)
      (hu.trans hH) hst (by linarith) (by linarith) hn hread
    have hsq := Real.sqrt_le_one.mpr hB
    have hsq' := Real.sqrt_le_sqrt hu
    have h1 := hw.mono ⟨Real.sqrt_nonneg _,hsq'.trans hsq⟩
      ⟨Real.sqrt_nonneg _,hsq⟩ hsq'
    have hlo := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 32*K*(n*D) by positivity)
    have hl' := mul_lt_mul_of_pos_right hsmall (show 0 < n*D by linarith)
    have hpos := mul_lt_mul_of_pos_left (show n*D < 2*(t-s) by linarith) hp
    linarith
  exact mesh_at_step hf hg hp ha hb hD (n := 1) (by norm_num) le_rfl
    (by linarith) hst (by linarith) (by linarith) hclose hread

end Probe
end Water
