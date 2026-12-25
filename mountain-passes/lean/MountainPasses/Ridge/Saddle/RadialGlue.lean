import MountainPasses.Ridge.Saddle.Directional

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

variable {d s c : ℝ} {z : ℂ}

def join (s : ℝ) := smoothTransition (s-1)
def patch (f : ℝ → ℝ) (c d s : ℝ) :=
  (1-join s)*(c*W f d s)+join s*s
def terrain (f : ℝ → ℝ) (c : ℝ) (z : ℂ) :=
  (1-join (‖z‖^2))*(c*S f z)+join (‖z‖^2)*quad z

/-- During the interpolation the old squared radius is no larger than
the target, so motion of the cutoff can only increase the radial speed. -/
structure Fits (f : ℝ → ℝ) (c : ℝ) : Prop where
  scale : FiniteScale f
  pos : 0 < c
  size : ∀ (d s : ℝ), s ∈ Icc (1:ℝ) 2 → c*W f d s ≤ s

theorem fits (g : FiniteScale f) : ∃ c, Fits f c := by
  obtain ⟨C,hC,h⟩ := W_bound g
  have hh := g.pos (by norm_num : (0:ℝ) < 2)
  refine ⟨(C*f 2)⁻¹,g,by positivity,fun d s hs => ?_⟩
  have hp : 0 < s := zero_lt_one.trans_le hs.1
  have hu : √s ≤ 2 := (sqrt_le_iff.mpr ⟨by norm_num,by linarith [hs.2]⟩)
  refine le_trans ?_ hs.1
  rw [inv_mul_le_iff₀ (by positivity : 0 < C*f 2),mul_one]
  exact (h d s hp).trans (mul_le_mul_of_nonneg_left
    (g.strict.monotoneOn (sqrt_pos.mpr hp) (by norm_num : (0:ℝ) < 2) hu) hC.le)

theorem join_sm : ContDiff ℝ ∞ join :=
  smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem join_mono : Monotone join := fun _ _ h => smoothTransition.monotone (sub_le_sub_right h 1)
theorem join_lo (hs : s ≤ 1) : join s = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)

theorem join_hi (hs : 2 ≤ s) : join s = 1 := smoothTransition.one_of_one_le (by linarith)
theorem join_range (s) : join s ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem patch_lo (hs : s ≤ 1) : patch f c d s = c*W f d s := by simp [patch,join_lo hs]
theorem patch_hi (hs : 2 ≤ s) : patch f c d s = s := by simp [patch,join_hi hs]

theorem terrain_lo (hz : ‖z‖ ≤ 1) : terrain f c z = c*S f z := by
  simp [terrain,join_lo (pow_le_one₀ (norm_nonneg z) hz)]
theorem quad_dir (z : ℂ) : ‖z‖^2 * direction z = quad z := by
  by_cases hz : z = 0
  · simp [hz,quad]
  rw [direction,mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]

theorem terrain_eq (f : ℝ → ℝ) (c : ℝ) (z : ℂ) :
    terrain f c z = patch f c (direction z) (‖z‖^2) * direction z := by
  by_cases hz : z = 0
  · simp [hz,terrain,quad,S,direction]
  rw [terrain,patch,add_mul,mul_assoc (join _),quad_dir, mul_assoc (1-_),mul_assoc c,W_level,
    S,if_neg hz]

theorem terrain_sm (g : FiniteScale f) (c : ℝ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (terrain f c) z := by
  have hj := join_sm.contDiffAt.comp z (contDiffAt_id.norm_sq (𝕜 := ℝ))
  exact ((contDiffAt_const.sub hj).mul (contDiffAt_const.mul (S_sm g hz))).add
    (hj.mul quad_sm.contDiffAt)

variable (H : Fits f c)
include H

theorem patch_cont (d : ℝ) (hs : 0 < s) :
    ContinuousAt (fun p : ℝ × ℝ => patch f c p.1 p.2) (d,s) := by
  have hj := join_sm.continuous.continuousAt.comp (x := (d,s)) continuousAt_snd
  exact ((continuousAt_const.sub hj).mul (continuousAt_const.mul (W_cont H.scale d hs))).add
    (hj.mul continuousAt_snd)

omit H in
theorem mix_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < (1-t)*a+t*b := by
  rcases ht.2.eq_or_lt with h|h
  · simpa [h] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha) (mul_nonneg ht.1 hb.le)

theorem patch_pos (d : ℝ) (hs : 0 < s) : 0 < patch f c d s :=
  mix_pos (mul_pos H.pos (W_pos H.scale d hs)) hs (join_range _)

theorem patch_deriv (d : ℝ) (hs : 0 < s) :
    DifferentiableAt ℝ (patch f c d) s ∧ 0 < deriv (patch f c d) s := by
  obtain ⟨h,hp⟩ := W_deriv H.scale d hs
  have hj := (join_sm.differentiable (by simp) s).hasDerivAt
  have hd := ((hj.const_sub 1).mul (h.hasDerivAt.const_mul c)).add
    (hj.mul (hasDerivAt_id' _))
  have hm : 0 ≤ deriv join s * (s-c*W f d s) := by
    by_cases ht : s ∈ Icc (1:ℝ) 2
    · exact mul_nonneg join_mono.deriv_nonneg (sub_nonneg.mpr (H.size d s ht))
    have hl : deriv join s = 0 := by
      rcases lt_or_ge s 1 with hh|hh
      · have he : join =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
          filter_upwards [gt_mem_nhds hh] with t ht
          exact join_lo (le_of_lt ht)
        rw [he.deriv_eq,deriv_const]
      have he : join =ᶠ[𝓝 s] (fun _ => (1:ℝ)) := by
        filter_upwards [lt_mem_nhds (lt_of_not_ge (fun hi => ht ⟨hh,hi⟩))] with t ht
        exact join_hi (le_of_lt ht)
      rw [he.deriv_eq,deriv_const]
    rw [hl,zero_mul]
  refine ⟨hd.differentiableAt,?_⟩
  have he : deriv (patch f c d) s = _ := hd.deriv
  rw [he]
  linarith only [hm,mix_pos (mul_pos H.pos hp) one_pos (join_range s)]

theorem patch_mono (d : ℝ) : StrictMonoOn (patch f c d) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ ht => (patch_deriv H d ht).1.continuousAt.continuousWithinAt)
    (fun _ ht => (patch_deriv H d (interior_subset ht)).2)

end MountainPasses.Ridge.Sector
