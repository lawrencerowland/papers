import Water.Straight

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Water.Detour
open Paired Paired.Sard

variable {K J : Set Plane} {p q r : Plane} {s t d e a b c : ℝ} {f : Plane → ℝ}

/-! A horizontal variation count at x gives the same number of
separated visits on the vertical line. Only strict crossings count. -/

structure Separated (g : ℝ → ℝ) (a : ℝ) (A : Finset ℝ) : Prop where
  on : ∀ y ∈ A, y ∈ strip ∧ a ≤ g y
  gap : ∀ y ∈ A, ∀ z ∈ A, y < z → ∃ w ∈ Ioo y z, g w < a

open Classical

def spanOpen (x y : ℝ) := Ioo (min x y) (max x y)
def steps (g : ℝ → ℝ) (τ : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  (Finset.range n).filter (fun i => x ∈ spanOpen (g (τ i)) (g (τ (i+1))))

variable {T : Trip (dry f a) P Q d} {τ : ℕ → ℝ} {n : ℕ} {x : ℝ}

def Trip.X (T : Trip (dry f a) P Q d) (t : ℝ) := (T.go t).1

theorem Trip.X_in (T : Trip (dry f a) P Q d) (t : ℝ) : T.X t ∈ strip := by
  have h := (T.inside t).1
  rw [← square_eq] at h
  exact h.1

theorem slab {x y : ℝ} (h : a ∈ spanOpen x y) : a ∈ uIcc x y := ⟨h.1.le,h.2.le⟩
theorem off_end {x y : ℝ} (h : a ∈ spanOpen x y) : y ≠ a := by
  rintro rfl
  rcases le_total x y with he|he
  · exact (h.2.trans_le (max_le he le_rfl)).false
  exact ((le_min he le_rfl).trans_lt h.1).false

theorem witness (T : Trip (dry f a) P Q d) (hm : Monotone τ) {i : ℕ}
    (hi : i ∈ steps T.X τ n x) :
    ∃ s ∈ Icc (τ i) (τ (i+1)), T.X s = x := by
  have hs := (Finset.mem_filter.mp hi).2
  have hv := slab hs
  have hc : Continuous T.X := T.lipschitz.continuous.fst
  have ht := intermediate_value_uIcc hc.continuousOn hv
  rwa [uIcc_of_le (hm (Nat.le_succ i))] at ht

theorem visits (h : LeastTime f a d) (T : Trip (dry f a) P Q d)
    (hm : Monotone τ) (hi : ∀ i : ℕ, τ i ∈ Icc 0 d) (n : ℕ) (x : ℝ) :
    ∃ A, Separated (fun y => f (x,y)) a A ∧ A.card = (steps T.X τ n x).card := by
  let J := steps T.X τ n x
  have hh : ∀ i ∈ J, ∃ s ∈ Icc (τ i) (τ (i+1)), T.X s = x :=
    fun _ h' => witness T hm h'
  choose! t ht hx using hh
  let Y := fun i => (T.go (t i)).2
  have hon (i : ℕ) (h' : i ∈ J) : Y i ∈ strip ∧ a ≤ f (x,Y i) := by
    have hs := T.inside (t i)
    have hy := hs.1
    rw [← square_eq] at hy
    exact ⟨hy.2,(by rw [← hx i h'];exact hs.2)⟩
  have hpair (i : ℕ) (hi' : i ∈ J) (j : ℕ) (hj' : j ∈ J) (hij : i < j) :
      ∃ z ∈ uIcc (Y i) (Y j), f (x,z) < a := by
    have ht' : τ (i+1) ≤ t j := (hm hij).trans (ht j hj').1
    have he' := off_end (show x ∈ spanOpen (T.X (τ i)) (T.X (τ (i+1))) from (Finset.mem_filter.mp hi').2)
    have hh' := obstruction (T := T) h ((hi i).1.trans (ht i hi').1)
      ((ht j hj').2.trans (hi _).2) ((hx i hi').trans (hx j hj').symm)
      ⟨τ (i+1),⟨(ht i hi').2,ht'⟩,fun he =>
        he' (he.trans (hx i hi'))⟩
    change ∃ z ∈ uIcc (Y i) (Y j), f (T.X (t i),z) < a at hh'
    rwa [hx i hi'] at hh'
  have hne (i : ℕ) (hi' : i ∈ J) (j : ℕ) (hj' : j ∈ J) (hij : i ≠ j) :
      ∃ z ∈ uIcc (Y i) (Y j), f (x,z) < a := by
    rcases lt_or_gt_of_ne hij with hu|hu
    · exact hpair i hi' j hj' hu
    rw [uIcc_comm];exact hpair j hj' i hi' hu
  refine ⟨J.image Y,⟨?_,?_⟩,Finset.card_image_of_injOn ?_⟩
  · intro y hy
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hy
    exact hon i hi'
  · intro y hy z hz hlt
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w,hw,hl⟩ := hne i hi' j hj' (fun he => hlt.ne (congrArg _ he))
    rw [uIcc_of_le hlt.le] at hw
    exact ⟨w,⟨hw.1.lt_of_ne (by rintro rfl;exact hl.not_ge (hon i hi').2),
      hw.2.lt_of_ne (by rintro rfl;exact hl.not_ge (hon j hj').2)⟩,hl⟩
  intro i hi' j hj' he
  by_contra hn
  obtain ⟨w,hw,hl⟩ := hne i hi' j hj' hn
  rw [he,uIcc_self,mem_singleton_iff] at hw
  exact hl.not_ge (hw.symm ▸ (hon j hj').2)

end Water.Detour
