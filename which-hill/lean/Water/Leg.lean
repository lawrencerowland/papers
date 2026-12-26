import MountainPasses.Polar

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
namespace Water.Down
open MountainPasses

/-! A route has finite speed. A nondecreasing account w pays for every
fall of height along it. Telescoping proves the budget simultaneously
on all partitions, even for a walk with infinitely many fluctuations. -/

abbrev unit := Icc (0:ℝ) 1
theorem begin_mem : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
theorem end_mem : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩

structure Trail (Ω : Set ℂ) (f : ℂ → ℝ) (x y : ℂ) (d : ℝ) where
  route : ℝ → ℂ
  w : ℝ → ℝ
  K : ℝ
  rate : 0 ≤ K
  start : route 0 = x
  finish : route 1 = y
  stays : ∀ t ∈ unit, route t ∈ Ω
  first : w 0 = 0
  last : w 1 = d
  control : ∀ s ∈ unit, ∀ t ∈ unit, s ≤ t →
    dist (route s) (route t) ≤ K*(t-s) ∧ w s ≤ w t ∧
    f (route s) - f (route t) ≤ w t - w s

def costs (Ω : Set ℂ) (f : ℂ → ℝ) (x y : ℂ) : Set ℝ :=
  {d | Nonempty (Trail Ω f x y d)}

variable {Ω : Set ℂ} {f : ℂ → ℝ} {x y z : ℂ} {d e s t : ℝ}

namespace Trail

variable (T : Trail Ω f x y d) (S : Trail Ω f y z e)

include T in
theorem amount : 0 ≤ d ∧ f x - f y ≤ d := by
  have h := (T.control 0 begin_mem 1 end_mem zero_le_one).2
  rwa [T.start,T.finish,T.first,T.last,sub_zero] at h

theorem pace : LipschitzOnWith ⟨T.K,T.rate⟩ T.route unit := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  change dist _ _ ≤ T.K * dist s t
  rcases le_total s t with h | h
  · rw [dist_comm s,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (T.control s hs t ht h).1
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
  exact (T.control t ht s hs h).1

theorem cont : ContinuousOn T.route unit := T.pace.continuousOn

theorem flip_time (hs : s ∈ unit) : 1-s ∈ unit := by
  constructor <;> linarith [hs.1,hs.2]

def reverse : Trail Ω f y x (d+f y-f x) where
  route := fun t => T.route (1-t)
  w := fun t => d+f y - (T.w (1-t)+f (T.route (1-t)))
  K := T.K
  rate := T.rate
  start := by simp [T.finish]
  finish := by simp [T.start]
  stays := fun _ h => T.stays _ (flip_time h)
  first := by simp [T.finish,T.last]
  last := by simp [T.start,T.first]
  control := by
    intro a ha b hb h
    obtain ⟨hd,hw,hf⟩ := T.control _ (flip_time hb) _ (flip_time ha) (by linarith)
    rw [dist_comm]
    exact ⟨by linarith,by linarith,by linarith⟩

theorem half_start (hs : s ∈ unit) (h : s ≤ 1/2) : 2*s ∈ unit :=
  ⟨by linarith [hs.1],by linarith⟩

theorem half_finish (hs : s ∈ unit) (h : ¬s ≤ 1/2) : 2*s-1 ∈ unit :=
  ⟨by linarith,by linarith [hs.2]⟩

def join : Trail Ω f x z (d+e) where
  route := fun t => if t ≤ 1/2 then T.route (2*t) else S.route (2*t-1)
  w := fun t => if t ≤ 1/2 then T.w (2*t) else d+S.w (2*t-1)
  K := 2*max T.K S.K
  rate := mul_nonneg (by norm_num) (le_max_of_le_left T.rate)
  start := by norm_num [T.start]
  finish := by norm_num [S.finish]
  stays := by
    intro a ha
    split
    next h => exact T.stays _ (half_start ha h)
    next h => exact S.stays _ (half_finish ha h)
  first := by norm_num [T.first]
  last := by norm_num [S.last]
  control := by
    intro a ha b hb h
    have hT := le_max_left T.K S.K
    have hS := le_max_right T.K S.K
    by_cases hb' : b ≤ 1/2
    · have ha' := h.trans hb'
      simp only [if_pos ha',if_pos hb']
      obtain ⟨hd,hw,hf⟩ := T.control _ (half_start ha ha') _ (half_start hb hb') (by linarith)
      exact ⟨by linarith [mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr h)],hw,hf⟩
    by_cases ha' : a ≤ 1/2
    · simp only [if_pos ha',if_neg hb']
      have h1 := half_start ha ha'
      have h2 := half_finish hb hb'
      obtain ⟨hd,hw,hf⟩ := T.control _ h1 _ end_mem h1.2
      obtain ⟨hd',hw',hf'⟩ := S.control _ begin_mem _ h2 h2.1
      rw [T.finish] at hd hf
      rw [T.last] at hw hf
      rw [S.start] at hd' hf'
      rw [S.first] at hw' hf'
      refine ⟨?_,by linarith,by linarith⟩
      apply (dist_triangle _ y _).trans
      linarith [mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr h1.2),
        mul_le_mul_of_nonneg_right hS h2.1]
    simp only [if_neg ha',if_neg hb']
    obtain ⟨hd,hw,hf⟩ := S.control _ (half_finish ha ha') _ (half_finish hb hb') (by linarith)
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hS (sub_nonneg.mpr h)],by linarith,by linarith⟩

end Trail
def ray (x v : ℂ) (t : ℝ) := x+t • v

theorem ray_dist (x v : ℂ) (h : s ≤ t) :
    dist (ray x v s) (ray x v t) = ‖v‖*(t-s) := by
  rw [dist_comm,dist_eq_norm,ray,ray,add_sub_add_left_eq_sub,← sub_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),mul_comm]

theorem ray_mem (x y : ℂ) (ht : t ∈ unit) : ray x (y-x) t ∈ segment ℝ x y := by
  rw [segment_eq_image']
  exact ⟨_,ht,rfl⟩

def straight (h : segment ℝ x y ⊆ Ω) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ s ∈ unit, ∀ t ∈ unit, s ≤ t →
      f (ray x (y-x) s)-f (ray x (y-x) t) ≤ c*(t-s)) : Trail Ω f x y c where
  route := ray x (y-x)
  w := fun t => c*t
  K := ‖y-x‖
  rate := norm_nonneg _
  start := by simp [ray]
  finish := by simp [ray]
  stays := fun _ ht => h (ray_mem _ _ ht)
  first := by simp
  last := by simp
  control := fun s hs t ht he =>
    ⟨(ray_dist _ _ he).le,mul_le_mul_of_nonneg_left he hc,by rw [← mul_sub];exact hf s hs t ht he⟩

def still (f : ℂ → ℝ) (hx : x ∈ Ω) : Trail Ω f x x 0 :=
  straight (by simpa) le_rfl (by simp [ray])

def rising (h : segment ℝ x y ⊆ Ω)
    (hf : MonotoneOn (fun t => f (ray x (y-x) t)) unit) : Trail Ω f x y 0 :=
  straight h le_rfl fun _ hs _ ht hst => (sub_nonpos.mpr (hf hs ht hst)).trans_eq
    (zero_mul _).symm

def linear {L : ℝ} (hs : segment ℝ x y ⊆ Ω) (hl : 0 ≤ L)
    (hf : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    (hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z‖ ≤ L) :
    Trail Ω f x y (L*dist x y) :=
  straight hs (mul_nonneg hl dist_nonneg) (by
    intro a ha b hb' he
    have hm := (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_fderiv_le hf hb
      (ray_mem x y hb') (ray_mem x y ha)
    rw [Real.norm_eq_abs,← dist_eq_norm,ray_dist x (y-x) he] at hm
    rw [dist_comm x,dist_eq_norm,mul_assoc]
    exact (le_abs_self _).trans hm)

theorem exists_cost (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hf : ContDiffOn ℝ 1 f Ω) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    (costs Ω f x y).Nonempty := by
  have hs := hc.segment_subset hx hy
  have hK : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen ho le_rfl).mono hs)
  have hl : 0 ≤ L := le_trans (norm_nonneg _) (hL x (left_mem_segment ..))
  exact ⟨_,⟨linear hs hl (fun z hz =>
    (hf.differentiableOn le_rfl).differentiableAt (ho.mem_nhds (hs hz))) hL⟩⟩

theorem bounded_cost : BddBelow (costs Ω f x y) :=
  ⟨0, fun _ ht => ht.elim fun T => T.amount.1⟩

end Water.Down
