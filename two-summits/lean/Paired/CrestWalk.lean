import Paired.Crest
/-! Walks can be carried in both directions by a placement. The descent
estimate is for every ordered partition of the same attaining walk. -/
noncomputable section
open Set TwoSummits
namespace Paired.Crest
open Sard
variable (A : Crest) (W : A.Placement)

theorem spine_at {y : ℝ} (hy : y ∈ Icc (-1) A.q) :
    (A.p y,y) ∈ frame := by
  have h : y ∈ strip := ⟨by linarith [hy.1],hy.2.trans A.rear.le⟩
  rw [← square_eq]
  exact ⟨A.p_in h,h⟩

theorem forced {X Y : ℝ → ℝ} (hw : Walk X Y) :
    ∃ t ∈ times, A.placed W (X t,Y t) ≤ A.R A.b := by
  let v := fun t => W.back (X t,Y t)
  have hc : ContinuousOn (fun t => (v t).2) times :=
    (W.bc.comp_continuousOn (hw.1.prodMk hw.2.1)).snd
  have h₁ := W.inv (-1,-1) (by norm_num [frame,Prod.le_def])
  have h₂ := W.inv (1,A.q) (by rw [← square_eq];exact ⟨by norm_num [strip],A.q_in⟩)
  rw [W.near] at h₁
  rw [W.far] at h₂
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hc
    (show A.b ∈ Icc (v (-1)).2 (v 1).2 from by
      simp only [v,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2.1,hw.2.2.2.2.2.1,h₁,h₂]
      exact Ioo_subset_Icc_self A.centre)
  have hh : v t ∈ strip ×ˢ strip := square_eq.symm ▸ W.onto (walk_in hw ht)
  exact ⟨t,ht,(A.below hh.1 hh.2).trans_eq (congrArg A.R he)⟩

def depth (t : ℝ) := -1+(A.q+1)*((t+1)/2)

theorem depth_mono : Monotone A.depth := by
  intro s t h
  unfold depth
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith)
    (by linarith [A.centre.1,A.centre.2]))

@[simp] theorem depth_first : A.depth (-1) = -1 := by simp [depth]
@[simp] theorem depth_last : A.depth 1 = A.q := by unfold depth;ring

theorem depth_in {t : ℝ} (ht : t ∈ times) : A.depth t ∈ Icc (-1) A.q :=
  ⟨A.depth_first ▸ A.depth_mono ht.1, A.depth_last ▸ A.depth_mono ht.2⟩

theorem trail :
    ∃ X Y, Walk X Y ∧ ∀ t ∈ times, A.placed W (X t,Y t) = A.R (A.depth t) := by
  let v := fun t => W.forward (A.p (A.depth t),A.depth t)
  have hc : Continuous v := W.fc.comp ((A.smoothP.continuous.comp
    (show Continuous A.depth by unfold depth;fun_prop)).prodMk (by unfold depth;fun_prop))
  refine ⟨fun t => (v t).1,fun t => (v t).2,
    ⟨hc.fst.continuousOn,hc.snd.continuousOn,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [v,A.p0,W.near]
  · simp [v,A.p0,W.near]
  · simp [v,A.p1,W.far]
  · simp [v,A.p1,W.far]
  · intro t ht
    exact (show v t ∈ strip ×ˢ strip from square_eq.symm ▸ W.into (A.spine_at (A.depth_in ht)))
  intro t ht
  have hu := A.spine_at (A.depth_in ht)
  change A.placed W (W.forward _) = _
  rw [A.placed_eq W hu]
  rw [← square_eq] at hu
  exact A.on_crest hu.2

theorem pass : bestPass (A.placed W) = A.R A.b := by
  apply greatest_pass
  intro r
  constructor
  · rintro ⟨X,Y,hw,h⟩
    obtain ⟨t,ht,hb⟩ := A.forced W hw
    exact (h t ht).trans hb
  intro hh
  obtain ⟨X,Y,hw,h⟩ := A.trail W
  exact ⟨X,Y,hw,fun t ht => (hh.trans (A.above (A.depth_in ht))).trans_eq (h t ht).symm⟩

theorem one_step {s t : ℝ} (hs : s ∈ Icc (-1) A.q) (ht : t ∈ Icc (-1) A.q) (hst : s ≤ t) :
    max (A.R s - A.R t) 0 ≤ A.R (min s A.b) - A.R (min t A.b) := by
  rcases le_total t A.b with h|h
  · rw [min_eq_left h,min_eq_left (hst.trans h)]
    exact max_le le_rfl (sub_nonneg.mpr (A.fall₁.antitoneOn ⟨hs.1,hst.trans h⟩ ⟨ht.1,h⟩ hst))
  rw [min_eq_right h]
  rcases le_total s A.b with h'|h'
  · rw [min_eq_left h']
    exact max_le (sub_le_sub_left (A.above ht) _) (sub_nonneg.mpr (A.above hs))
  rw [min_eq_right h',sub_self]
  exact max_le (sub_nonpos.mpr (A.rise₂.monotoneOn ⟨h',hs.2⟩ ⟨h,ht.2⟩ hst)) le_rfl

theorem descent (L : ℝ) :
    (∃ X Y, Walk X Y ∧ Within (fun t => A.placed W (X t,Y t)) L) ↔ 800 - A.R A.b ≤ L := by
  constructor
  · rintro ⟨X,Y,hw,h⟩
    obtain ⟨t,ht,hm⟩ := A.forced W hw
    have h' := includes_drop h ht
    rw [hw.2.2.1,hw.2.2.2.1,(A.admissible W).left] at h'
    linarith
  intro h
  obtain ⟨X,Y,hw,he⟩ := A.trail W
  refine ⟨X,Y,hw,?_⟩
  intro n τ hm ha hb
  let f := fun i => A.R (min (A.depth (τ i)) A.b)
  have hr (i : ℕ) (hi : i ≤ n) : τ i ∈ times :=
    ⟨ha ▸ hm (Nat.zero_le i),hb ▸ hm hi⟩
  refine le_trans (b := ∑ i ∈ Finset.range n, (f i - f (i+1))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    have ht := Finset.mem_range.mp hi
    dsimp only
    rw [he _ (hr i ht.le),he _ (hr (i+1) ht)]
    exact A.one_step (A.depth_in (hr i ht.le)) (A.depth_in (hr (i+1) ht))
      (A.depth_mono (hm (Nat.le_succ i)))
  rw [Finset.sum_range_sub']
  simpa only [f,ha,hb,A.depth_first,A.depth_last,min_eq_left A.centre.1.le,
    min_eq_right A.centre.2.le,A.near800] using h

end Paired.Crest
