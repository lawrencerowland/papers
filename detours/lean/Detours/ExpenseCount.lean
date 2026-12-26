import Detours.Tilt

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

variable {d B a M : ℝ} {k : ℕ} {f : Plane → ℝ} {τ : ℕ → ℝ}
open Classical

theorem visits (hf : ContDiff ℝ ∞ f) (h : Shortest (tilt f a) d B) (T : Trip yard P Q d)
    (hT : Account (tilt f a ∘ T.go) 0 d B)
    (hm : Monotone τ) (hi : ∀ i : ℕ, τ i ∈ Icc 0 d) (n : ℕ) (x : ℝ) :
    ∃ A, Marked (fun y => slope f (x,y)) a A ∧ A.card = (steps T.X τ n x).card := by
  let J := steps T.X τ n x
  have hh : ∀ i ∈ J, ∃ s ∈ Icc (τ i) (τ (i+1)), T.X s = x :=
    fun _ h' => witness T hm h'
  choose! t ht hx using hh
  let Y := fun i => (T.go (t i)).2
  have hon (i : ℕ) (_ : i ∈ J) : Y i ∈ strip := by
    have hs := T.inside (t i)
    have hy := hs.1
    rw [← square_eq] at hy
    exact hy.2
  have hpair (i : ℕ) (hi' : i ∈ J) (j : ℕ) (hj' : j ∈ J) (hij : i < j) :
      ∃ z ∈ spanOpen (Y i) (Y j), slope f (x,z) = a := by
    have ht' : τ (i+1) ≤ t j := (hm hij).trans (ht j hj').1
    have he' := off_end (show x ∈ spanOpen (T.X (τ i)) (T.X (τ (i+1))) from (Finset.mem_filter.mp hi').2)
    have hh' := obstruction (T := T) (tilt_cont hf.continuous a) h hT ((hi i).1.trans (ht i hi').1)
      ((ht j hj').2.trans (hi _).2) ((hx i hi').trans (hx j hj').symm)
      ⟨τ (i+1),⟨(ht i hi').2,ht'⟩,fun he =>
        he' (he.trans (hx i hi'))⟩
    obtain ⟨z,hz,hd⟩ := hh'
    refine ⟨z,hz,?_⟩
    rw [← hx i hi']
    exact sub_eq_zero.mp ((tilted_deriv hf _ z a).symm.trans hd)
  have hne (i : ℕ) (hi' : i ∈ J) (j : ℕ) (hj' : j ∈ J) (hij : i ≠ j) :
      ∃ z ∈ spanOpen (Y i) (Y j), slope f (x,z) = a := by
    rcases lt_or_gt_of_ne hij with hu|hu
    · exact hpair i hi' j hj' hu
    rw [spanOpen,min_comm,max_comm];exact hpair j hj' i hi' hu
  refine ⟨J.image Y,⟨?_,?_⟩,Finset.card_image_of_injOn ?_⟩
  · intro y hy
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hy
    exact hon i hi'
  · intro y hy z hz hlt
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w,hw,hl⟩ := hne i hi' j hj' (fun he => hlt.ne (congrArg _ he))
    rw [spanOpen,min_eq_left hlt.le,max_eq_right hlt.le] at hw
    exact ⟨w,⟨hw.1.le,hw.2⟩,hl⟩
  intro i hi' j hj' he
  by_contra hn
  obtain ⟨w,hw,_⟩ := hne i hi' j hj' hn
  rw [he,spanOpen,min_self,max_self] at hw
  exact (hw.1.trans hw.2).false

theorem count_tilt (hf : ContDiff ℝ ∞ f) (h : Shortest (tilt f a) d B)
    (T : Trip yard P Q d) (hT : Account (tilt f a ∘ T.go) 0 d B)
    (hm : 0 < M) (hk : 0 < k)
    (hg : ∀ x ∈ strip, FlatOn (fun y => slope f (x,y)) k M a) :
    eVariationOn T.X (Icc 0 d) ≤ (k : ℝ≥0∞) *
      (4 + ∫⁻ z, toll M k a z ∂law (slope f)) := by
  have hs := (slope_smooth hf).continuous.measurable
  rw [law,lintegral_map (toll_one M k a) hs,product,
    lintegral_prod (fun p => toll M k a (slope f p)) ((toll_one M k a).comp hs).aemeasurable,
    ← first_visit,← lintegral_add_left (measurable_const (a := (1:ℝ≥0∞))),
    ← lintegral_const_mul' _ _ (by simp)]
  apply iSup_le
  rintro ⟨n,⟨τ,ht,hi⟩⟩
  rw [← read_steps T.X_in]
  apply setLIntegral_mono' measurableSet_Icc
  intro x hx
  obtain ⟨A,hA,he⟩ := visits hf h T hT ht hi n x
  rw [← he]
  exact count_marked hk (funds hm (hg _ hx)) hA

end Descent
end Detours
