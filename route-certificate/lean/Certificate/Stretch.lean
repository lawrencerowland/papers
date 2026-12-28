import Certificate.Slack

noncomputable section
open Set Filter Topology Real TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
open scoped ContDiff
open Detours.Descent (Account)
namespace Route
namespace Stretch

variable {N : Ruler} {f h : Plane → ℝ} {b c d s ε L x y : ℝ}

/-- A small smooth increase of vertical relief in the entire band
accessible with b metres. Near the rim it preserves height zero. -/
def edit (b x : ℝ) := x - 800 * smoothTransition (x/(800-b))
def change (b ε x : ℝ) := x + ε*edit b x

theorem edit_smooth (b : ℝ) : ContDiff ℝ ∞ (edit b) := by
  have ht : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold edit
  fun_prop

theorem zero (b ε : ℝ) : change b ε 0 = 0 := by
  simp [change,edit,smoothTransition.zero_of_nonpos]

theorem upper (hb : b < 800) (ε : ℝ) (hx : 800-b ≤ x) :
    change b ε x = x+ε*(x-800) := by
  unfold change edit
  rw [smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hb)).mpr hx),mul_one]

theorem top (hb : 0 ≤ b) (hb' : b < 800) (ε : ℝ) : change b ε 800 = 800 := by
  rw [upper hb' ε (by linarith : 800-b ≤ 800),sub_self,mul_zero,add_zero]

theorem edit_lip (b : ℝ) : ∃ L : ℝ, 0 < L ∧
    ∀ x ∈ Icc (0:ℝ) 800, ∀ y ∈ Icc (0:ℝ) 800, |edit b x - edit b y| ≤ L*|x-y| := by
  have hs := edit_smooth b
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=800)).exists_bound_of_continuousOn
    (hs.continuous_fderiv (by simp)).continuousOn
  refine ⟨max D 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x hx y hy
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs (x-y)]
  exact (convex_Icc (0:ℝ) 800).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hs.differentiable (by simp) z)
    (fun z hz => (hD z hz).trans (le_max_left _ _)) hy hx

def Lip (b L : ℝ) :=
  ∀ x ∈ Icc (0:ℝ) 800, ∀ y ∈ Icc (0:ℝ) 800, |edit b x - edit b y| ≤ L*|x-y|

theorem increasing (hl : Lip b L) (he : 0 < ε) (hee : ε*L < 1) :
    StrictMonoOn (change b ε) (Icc 0 800) := by
  intro x hx y hy h
  have hc := (le_abs_self _).trans (hl x hx y hy)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h.le)] at hc
  unfold change
  linarith [mul_le_mul_of_nonneg_left hc he.le,mul_lt_mul_of_pos_right hee (sub_pos.mpr h)]

theorem height_range (hf : Admissible f) (p) (hp : p ∈ frame) :
    f p ∈ Icc (0:ℝ) 800 := by
  refine ⟨?_,(hf.ceiling p hp).1⟩
  by_cases hi : p ∈ Sard.inner
  · exact (hf.pos p hi).le
  exact (hf.rim p hp hi).ge

theorem admissible (hf : Admissible f) (hb : 0 ≤ b) (hb' : b < 800)
    (hm : StrictMonoOn (change b ε) (Icc 0 800)) : Admissible (change b ε ∘ f) := by
  have hs := (edit_smooth b).comp hf.smooth
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact hf.smooth.add (contDiff_const.mul hs)
  · intro p hp hi
    rw [Function.comp_apply,hf.rim p hp hi,zero]
  · intro p hp
    have h := hm (by norm_num : (0:ℝ) ∈ Icc 0 800)
      (height_range hf _ (inner_sub hp)) (hf.pos _ hp)
    rwa [zero] at h
  · rw [Function.comp_apply,hf.left,top hb hb']
  · rw [Function.comp_apply,hf.right,top hb hb']
  intro p hp
  rw [← hf.maxima _ hp]
  constructor
  · intro he
    apply Filter.Eventually.mono
      (he.and (eventually_mem_set.mpr self_mem_nhdsWithin))
    exact fun y h => (hm.le_iff_le (height_range hf y h.2) (height_range hf p hp)).mp h.1
  intro he
  apply Filter.Eventually.mono
    (he.and (eventually_mem_set.mpr self_mem_nhdsWithin))
  exact fun y h => hm.monotoneOn (height_range hf y h.2) (height_range hf p hp) h.1

theorem edit_exists (hf : Admissible f) (hb : 0 ≤ b) (hb' : b < 800) (hs : 0 < s) :
    ∃ ε > 0, StrictMonoOn (change b ε) (Icc 0 800) ∧
      Admissible (change b ε ∘ f) ∧ ∀ N, Drift N f (change b ε ∘ f) s := by
  obtain ⟨L,hl,hL⟩ := edit_lip b
  obtain ⟨M,hm,hM⟩ := lip_on hf
  obtain ⟨ε,he,he'⟩ := exists_between (lt_min (one_div_pos.mpr hl)
    (div_pos hs (show 0 < L*(M+1) by positivity)))
  obtain ⟨j,k⟩ := lt_min_iff.mp he'
  have hi := increasing (b:=b) hL he ((lt_div_iff₀ hl).mp j)
  refine ⟨ε,he,hi,admissible hf hb hb' hi,fun N => ⟨hs.le,?_⟩⟩
  intro p hp q hq
  have hu : dist p q ≤ N.step p q := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le (N.horiz _ _) (N.vert _ _)
  have hh : ε*(L*M) ≤ s := by
    linarith [(lt_div_iff₀ (by positivity : 0 < L*(M+1))).mp k,mul_pos he hl]
  have hv := hL _ (height_range hf _ hp) _ (height_range hf _ hq)
  simp only [Function.comp_apply,change,add_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos he]
  calc
    _ ≤ ε*(L*(M*N.step p q)) := mul_le_mul_of_nonneg_left
      (hv.trans (mul_le_mul_of_nonneg_left ((hM p hp q hq).trans
        (mul_le_mul_of_nonneg_left hu hm)) hl.le)) he.le
    _ = ε*(L*M)*N.step p q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh ((dist_nonneg).trans hu)

end Stretch
end Route
