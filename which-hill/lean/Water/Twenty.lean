import Water.ScaleRead

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Compass
open Paired Paired.Sard

open Last SixCases LocalView Movie

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! At any positive scale the uncut dial is identified by at most
twenty readings. Their locations do not depend on the answer. -/

variable {L k : ℝ}

def frequencies (L : ℝ) : Finset ℝ :=
  {L^2,4*L^2,9*L^2,4*L^2-1/100,4*L^2+1/100}

def points (L : ℝ) : Finset Plane :=
  ((frequencies L).image fun k => k⁻¹) ×ˢ marks

theorem count (L : ℝ) : (points L).card ≤ 20 := by
  have hm : marks.card ≤ 4 := by
    unfold marks
    iterate 3 apply (Finset.card_insert_le ..).trans; apply Nat.succ_le_succ
    simp
  have hf : (frequencies L).card ≤ 5 := by
    unfold frequencies
    iterate 4 apply (Finset.card_insert_le ..).trans; apply Nat.succ_le_succ
    simp
  rw [points,Finset.card_product]
  exact Nat.mul_le_mul (Finset.card_image_le.trans hf) hm

theorem large (hl : 128 ≤ L^2) (hk : k ∈ frequencies L) : L^2 ≤ k := by
  simp only [frequencies,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> linarith

theorem rows_equal (hl : 128 ≤ L^2)
    (he : ∀ p ∈ points L, landscape u p = landscape v p) (hk : k ∈ frequencies L) :
    location u k⁻¹ = location v k⁻¹ := by
  have hp := hl.trans (large hl hk)
  apply get_location ⟨inv_pos.mpr (by linarith : 0 < k),by rw [one_div];exact inv_anti₀ (by norm_num) hp⟩
  exact fun y hy => he (k⁻¹,y) (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hk,hy⟩)

theorem unique_dial (hp : 0 < L) (hl : 128 ≤ L^2) (hs : sin L = 1)
    (hu : u ∈ Icc (97:ℝ) 100) (hv : v ∈ Icc (97:ℝ) 100)
    (he : ∀ p ∈ points L, landscape u p = landscape v p) : u = v := by
  have h₁ := rows_equal hl he (k := L^2) (by simp [frequencies])
  have h₂ := rows_equal hl he (k := 4*L^2) (by simp [frequencies])
  have h₃ := rows_equal hl he (k := 9*L^2) (by simp [frequencies])
  rcases lt_or_ge u 99 with h|h <;> rcases lt_or_ge v 99 with j|j
  · rw [low_wave h.le hp hl,low_wave j.le hp hl,hs,mul_one,mul_one] at h₁
    exact (decreasing hp).injOn ⟨hu.1,h.le⟩ ⟨hv.1,j.le⟩ h₁
  · exact (separate h j hp hl hs h₁ h₂ h₃).elim
  · exact (separate j h hp hl hs h₁.symm h₂.symm h₃.symm).elim
  have hvw : ∀ k ∈ frequencies L, waveAt u k = waveAt v k := by
    intro k hk
    have hk' := hl.trans (large hl hk)
    rw [← high_wave h hk',← high_wave j hk']
    exact rows_equal hl he hk
  exact high_unique (k := 4*L^2) ⟨h,hu.2⟩ ⟨j,hv.2⟩ (hvw _ (by simp [frequencies]))
    (hvw _ (by simp [frequencies])) (hvw _ (by simp [frequencies]))

theorem choose_scale (hd : 0 < d) : ∃ L > (0:ℝ), 128 ≤ L^2 ∧ sin L = 1 ∧ d⁻¹ < L^2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((128+d⁻¹)/(2*π))
  have hh := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp hn
  have hp : 0 < d⁻¹ := inv_pos.mpr hd
  let L := π/2 + n*(2*π)
  have hl : 128+d⁻¹ < L := by unfold L;linarith [pi_pos]
  have ht : L ≤ L^2 := by nlinarith
  exact ⟨L,by linarith,by linarith,by rw [sin_add_nat_mul_two_pi,sin_pi_div_two],by linarith⟩

def panel (A : Finset Plane) (d : ℝ) : Prop :=
  A.card ≤ 20 ∧ (∀ p ∈ A, p ∈ frame ∧ p.1 ∈ Ioo (0:ℝ) d) ∧
    ∀ u ∈ Icc (97:ℝ) 100, ∀ v ∈ Icc (97:ℝ) 100,
      (∀ p ∈ A, landscape u p = landscape v p) → u = v

theorem twenty (hd : 0 < d) : ∃ A, panel A d := by
  obtain ⟨L,hp,hl,hs,hd'⟩ := choose_scale hd
  refine ⟨points L,count _,?_,fun _ hu _ hv => unique_dial hp hl hs hu hv⟩
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
  have h₁ := large hl hk
  have h₂ : 0 < k := by linarith
  have h₃ : k⁻¹ ≤ 1/128 := by rw [one_div];exact inv_anti₀ (by norm_num) (hl.trans h₁)
  have h₄ := abs_le.mp (mark_bounds hy)
  have h₅ := inv_pos.mpr h₂
  refine ⟨?_,h₅,(inv_lt_comm₀ h₂ hd).mpr (hd'.trans_le h₁)⟩
  rw [← square_eq]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith [h₄.1],by linarith [h₄.2]⟩⟩

end Water.Compass
