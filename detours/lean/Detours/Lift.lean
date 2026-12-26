import Detours.Clean

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {η K s d u w : ℝ} {f : Plane → ℝ}

def increase (K u w : ℝ) := min (u^2) ((1-K*w)*w*u^2)

theorem raise_point (H : Control f K) (hs : s ∈ Ioo (200:ℝ) 400)
    (hu : 0 < u) (hw : 0 < w) (hw' : K*w < 1) (hb : K*(w*K) < 1)
    {p : Plane} (hp : p ∈ allow f s (bad f s u)) :
    push f w p ∈ Water.Detour.dry f (s+increase K u w) := by
  let A := fderiv ℝ f p
  have hq : push f w p ∈ frame := by
    apply H.margin _ ⟨hp.1.1,hs.1.le.trans hp.1.2⟩
    rw [push_dist hw]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((vec_le _).trans (H.slope _ hp.1.1)) hw.le) H.pos.le) hb
  have ht := first_order H.hill H.pos H.variation hp.1.1 hq
  rw [push_dist hw,show push f w p-p = w • vec (fderiv ℝ f p) by
    rw [push,add_sub_cancel_left],map_smul,smul_eq_mul,abs_le] at ht
  have he : f p + (1-K*w)*w*‖vec A‖^2 ≤ f (push f w p) := by
    have hl := mul_le_mul_of_nonneg_left (square_le A) hw.le
    dsimp [A] at hl ⊢
    nlinarith [ht.1]
  have hc := mul_pos (sub_pos.mpr hw') hw
  refine ⟨hq,le_trans ?_ he⟩
  by_cases hi : f p ≤ s+u^2
  · have hg : u < ‖vec A‖ := lt_of_not_ge (fun h => hp.2 ⟨hp.1,hi,h⟩)
    exact add_le_add hp.1.2 ((min_le_right ..).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hg.le _) hc.le))
  exact le_trans (add_le_add_left (min_le_left ..) _)
    (((lt_of_not_ge hi).le).trans (le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg _))))

theorem raise_trip (H : Control f K) (hs : s ∈ Ioo (200:ℝ) 400)
    (hu : 0 < u) (hw : 0 < w) (hw' : K*w < 1) (hb : K*(w*K) < 1)
    (T : Trip (allow f s (bad f s u)) P Q d) :
    crosses f (s+increase K u w) ((1+2*w*K)*d) := by
  let γ := push f w ∘ T.go
  let v := fun t : ℝ => (1+2*w*K)*t
  let M := Water.Detour.dry f (s+increase K u w)
  have he : Nonempty (Trip M (γ 0) (γ d) (v d-v 0)) := by
    apply clock (γ:=γ) (v:=v) (K:=M) T.nonneg
      (fun x _ => raise_point H hs hu hw hw' hb (T.inside x)) (by unfold v;fun_prop)
    intro x _ y _ hxy
    apply le_trans (push_span hw H.variation H.pos (T.inside x).1.1 (T.inside y).1.1)
    unfold v
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (T.speed x y hxy) (by have := H.pos;positivity)
  have h₁ : γ 0 = P := by
    rw [show γ 0 = push f w (T.go 0) from rfl,T.start,fix_max H.hill (Or.inl rfl)]
  have h₂ : γ d = Q := by
    rw [show γ d = push f w (T.go d) from rfl,T.stop,fix_max H.hill (Or.inr rfl)]
  rw [h₁,h₂,show v 0 = 0 from mul_zero _,sub_zero] at he
  exact he

/-- At an ordinary level a single rise works for every controlled terrain
with the given height distribution, and for every route budget at once. -/
theorem uniform (μ : Measure ℝ) (hs : s ∈ Ioo (200:ℝ) 400)
    (ho : s ∉ MountainPasses.exceptional μ) (hk : 0 < K) (he : 0 < η) :
    ∃ t > s, ∀ f, Control f K → law f = μ →
      ∀ d, crosses f s d → crosses f t ((1+η)*d) := by
  obtain ⟨N,u,h⟩ := choose_scale ho hk (half_pos he)
  have he₀ : Tendsto (fun w : ℝ => K*w) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun w : ℝ => K*w) by fun_prop).continuousWithinAt
      (s:=Ioi 0) (x:=0) |>.tendsto
  have he₁ : Tendsto (fun w : ℝ => K*(w*K)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun w : ℝ => K*(w*K)) by fun_prop).continuousWithinAt
      (s:=Ioi 0) (x:=0) |>.tendsto
  have he₂ : Tendsto (fun w : ℝ => (1+2*w*K)*(1+η/2)) (𝓝[>] 0) (𝓝 (1+η/2)) := by
    simpa using (show Continuous (fun w : ℝ => (1+2*w*K)*(1+η/2)) by fun_prop).continuousWithinAt
      (s:=Ioi 0) (x:=0) |>.tendsto
  obtain ⟨w,hw,h₀,h₁,h₂⟩ := ((show ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w from self_mem_nhdsWithin).and
    ((he₀.eventually (gt_mem_nhds zero_lt_one)).and
    ((he₁.eventually (gt_mem_nhds zero_lt_one)).and
      (he₂.eventually (gt_mem_nhds (show 1+η/2<1+η by linarith)))))).exists
  have hi : 0 < increase K u w :=
    lt_min (pow_pos h.lo 2) (mul_pos (mul_pos (sub_pos.mpr h₀) hw) (pow_pos h.lo 2))
  refine ⟨_,lt_add_of_pos_right s hi,?_⟩
  rintro g H rfl D hD
  have hd : 1 ≤ D := by
    have ht := hD.some.speed 0 D hD.some.nonneg
    rw [hD.some.start,hD.some.stop] at ht
    norm_num [span,P,Q] at ht
    linarith
  have hh := raise_trip H hs h.lo hw h₀ h₁ (h.clean H hs hD).some
  apply Water.Detour.slow hh.some
  calc
    _ ≤ (1+2*w*K)*((1+η/2)*D) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ ≤ _ := by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right h₂.le (by linarith)

end Jump
end Detours
