import Detours.DipTurns

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

open Ridge Waves
open Water.Last Water.Wrap Water.Spiral
local notation "S" => Real.smoothTransition

def hills (N : Plan) := land (sway (frequency N))

variable {N : Plan} {n i : ℕ} {d δ : ℝ}

theorem climb (ha : Slow (frequency N)) (hn : 32 ≤ n)
    (hm : 1 ≤ N n) (hd : δ ≤ exp (-16*n))
    (T : Trip yard P Q d) (hT : Account (hills N ∘ T.go) 0 d (400+δ)) :
    (N n:ℝ)/2048 ≤ d := by
  let w := sway (frequency N)
  let u := row n (N n)
  have hw : Works w := works_sway ha
  have hg := gates hn hm hd
  have hc : Continuous (Y ∘ T.go) := Y_cont.comp T.lipschitz.continuous
  have h0 : (Y ∘ T.go) 0 = -1 := by simp [T.start]
  have hq : (Y ∘ T.go) d = 1 := by simp [T.stop]
  have hi (i : ℕ) (hi : i ≤ N n) :
      ∃ t ∈ Icc (0:ℝ) d, Y (T.go t) = u i ∧ (i:ℝ)/2048 ≤ d-t := by
    induction i with
    | zero =>
      have hs := hg.on 0 hi
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc T.nonneg hc.continuousOn
        (show u 0 ∈ Icc ((Y ∘ T.go) 0) ((Y ∘ T.go) d) by
          rw [h0,hq];exact ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hs.1.le,
            hs.2.trans (by norm_num)⟩)
      exact ⟨t,ht,he,by push_cast;linarith [ht.2]⟩
    | succ i ih =>
      have hl : i < N n := hi
      obtain ⟨t,ht,he,hcst⟩ := ih hl.le
      obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht.1 hc.continuousOn
        (show u (i+1) ∈ Icc ((Y ∘ T.go) 0) ((Y ∘ T.go) t) from
          ⟨h0.trans_le ((by norm_num : (-1:ℝ) ≤ 0).trans (hg.on _ hi).1.le),
            (hg.order i hl).le.trans_eq he.symm⟩)
      have heq : centre w (u (i+1)) = - centre w (u i) := by
        rw [show w = sway (frequency N) from rfl,show u = row n (N n) from rfl,
          extreme hn hm hi,extreme hn hm hl.le,pow_succ];ring
      have ha' : |centre w (u i)| = amplitude := by
        change |centre (sway (frequency N)) (row n (N n) i)| = _
        rw [extreme hn hm hl.le,abs_mul,abs_pow]
        norm_num [amplitude]
      have hp : (n:ℝ) ≤ (4*u i)⁻¹ := by
        unfold u;rw [at_row];linarith [(middle hm hl.le).1]
      have hu : (4*u (i+1))⁻¹ ≤ n+1 := by
        unfold u;rw [at_row];linarith [(middle hm hi).2]
      have hh := forced hw hT hs.1 hs.2 ht.2 (hg.on _ hl.le) (hg.on _ hi).1
        (hg.order i hl).le he hs' (hg.low _ hi) heq ha' hn hp hu hd
      exact ⟨s,⟨hs.1,hs.2.trans ht.2⟩,hs',by push_cast;linarith⟩
  obtain ⟨t,ht,_,hh⟩ := hi (N n) le_rfl
  linarith [ht.1]

theorem ramp (ha : Slow (frequency N)) (hn : 32 ≤ n)
    (hm : 1 ≤ N n) (hp : 0 < δ) (hd : δ ≤ exp (-16*n)) :
    (N n:ℝ)/2048 ≤ D (hills N) δ := by
  have hf : Admissible (hills N) := valid_land (works_sway ha)
  have h := fits_iff.mp (attained_D hf hp).1
  rw [show bestPass (hills N) = 400 from summit_pass (works_sway ha),
    show (800:ℝ)-400=400 by norm_num] at h
  obtain ⟨T,hT⟩ := h
  exact climb ha hn hm hd T hT

theorem steep {R : ℝ → ℝ} (hR : Subpower R) (ha : Slow (frequency N))
    (hm : ∀ᶠ n in atTop, N n = schedule R n) (C : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, C * (1+|R δ|) < D (hills N) δ := by
  filter_upwards [rising.eventually hm,rising.eventually (sized hR zero_lt_one),
    rising.eventually (eventually_ge_atTop 32),
    (tendsto_natCast_atTop_atTop.comp rising).eventually (eventually_ge_atTop (2048*C)),
    Ioo_mem_nhdsGT zero_lt_one] with δ he hs hn hc hd
  have hw := covered hd.1 hd.2
  have h1 : 2048*C ≤ (index δ:ℝ) := hc
  have h2 := hs.2.2 _ hw
  apply lt_of_lt_of_le _ (ramp ha hn (by rw [he];exact enough R _) hd.1 hw.2)
  rw [he,lt_div_iff₀ (by norm_num),schedule,Nat.cast_add,Nat.cast_one]
  apply lt_of_le_of_lt _ (Nat.lt_floor_add_one _)
  rw [show C * (1+|R δ|) * 2048 = 2048*C*(1+|R δ|) by ring]
  exact mul_le_mul h1 (add_le_add le_rfl h2) (by positivity) (Nat.cast_nonneg _)

end Descent
end Detours
