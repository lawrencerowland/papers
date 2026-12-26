import Water.Centre

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Wrap
open Paired Paired.Sard Paired.Layout

/-! Transport of the exact pass and the least total descent by a
smooth change of map coordinates. No area hypothesis is made here. -/

structure Warp where
  map : Plane ≃ₜ Plane
  smooth : ContDiff ℝ ∞ map
  backward : ContDiff ℝ ∞ map.symm
  square : ∀ z, map z ∈ frame ↔ z ∈ frame
  inside : ∀ z, map z ∈ Paired.Sard.inner ↔ z ∈ Paired.Sard.inner
  left : map (-1,-1) = (-1,-1)
  right : map (1,1) = (1,1)

namespace Warp

variable (W : Warp) {f : Plane → ℝ} {z : Plane} {X Y : ℝ → ℝ}

def flip : Warp where
  map := W.map.symm
  smooth := W.backward
  backward := W.smooth
  square := fun z => by simpa using (W.square (W.map.symm z)).symm
  inside := fun z => by simpa using (W.inside (W.map.symm z)).symm
  left := W.map.symm_apply_eq.mpr W.left.symm
  right := W.map.symm_apply_eq.mpr W.right.symm

def thenMap (V : Warp) : Warp where
  map := W.map.trans V.map
  smooth := V.smooth.comp W.smooth
  backward := W.backward.comp V.backward
  square := fun z => (V.square _).trans (W.square z)
  inside := fun z => (V.inside _).trans (W.inside z)
  left := by simp only [Homeomorph.trans_apply,W.left,V.left]
  right := by simp only [Homeomorph.trans_apply,W.right,V.right]

theorem into : MapsTo W.map frame frame := fun z hz => (W.square z).mpr hz

theorem admissible (hf : Admissible f) : Admissible (f ∘ W.map) := by
  refine ⟨hf.smooth.comp W.smooth,fun z hz hn =>
    hf.rim _ (W.into hz) (mt (W.inside z).mp hn),
    fun z hz => hf.pos _ ((W.inside z).mpr hz),?_,?_,?_⟩
  · rw [Function.comp_apply,W.left,hf.left]
  · rw [Function.comp_apply,W.right,hf.right]
  intro z hz
  constructor
  · intro hm
    have hh : IsLocalMaxOn f frame (W.map z) := by
      have ht : Tendsto W.map.symm (𝓝[frame] (W.map z)) (𝓝[frame] z) := by
        have ha := W.map.symm.continuous.continuousWithinAt (s := frame) (x := W.map z)
          |>.tendsto_nhdsWithin (show MapsTo W.map.symm frame frame from W.flip.into)
        rwa [W.map.symm_apply_apply] at ha
      change ∀ᶠ x in 𝓝[frame] z, f (W.map x) ≤ f (W.map z) at hm
      change ∀ᶠ x in 𝓝[frame] (W.map z), f x ≤ f (W.map z)
      filter_upwards [ht.eventually hm] with x hx
      simpa using hx
    rcases (hf.maxima _ (W.into hz)).mp hh with h|h
    · exact Or.inl (W.map.injective (h.trans W.left.symm))
    exact Or.inr (W.map.injective (h.trans W.right.symm))
  intro hm
  have hh : f (W.map z) = 800 := by
    rcases hm with rfl|rfl
    · rw [W.left,hf.left]
    rw [W.right,hf.right]
  apply IsMaxOn.localize
  intro x hx
  exact (hf.ceiling _ (W.into hx)).1.trans_eq hh.symm

theorem critical (hf : ContDiff ℝ ∞ f) (hd : fderiv ℝ (f ∘ W.map) z = 0) :
    fderiv ℝ f (W.map z) = 0 := by
  have he : (f ∘ W.map) ∘ W.map.symm = f := by ext; simp
  have hh := fderiv_comp (W.map z)
    ((hf.comp W.smooth).differentiable (by simp) (W.map.symm (W.map z)))
    (W.backward.differentiable (by simp) (W.map z))
  rw [he,W.map.symm_apply_apply,hd] at hh
  simpa using hh

theorem walk (hw : Walk X Y) :
    Walk (fun t => (W.map (X t,Y t)).1) (fun t => (W.map (X t,Y t)).2) := by
  have hh := W.map.continuous.comp_continuousOn (hw.1.prodMk hw.2.1)
  refine ⟨hh.fst,hh.snd,?_,?_,?_,?_,?_⟩
  · simp only [hw.2.2.1,hw.2.2.2.1,W.left]
  · simp only [hw.2.2.1,hw.2.2.2.1,W.left]
  · simp only [hw.2.2.2.2.1,hw.2.2.2.2.2.1,W.right]
  · simp only [hw.2.2.2.2.1,hw.2.2.2.2.2.1,W.right]
  intro t ht
  exact (show W.map (X t,Y t) ∈ strip ×ˢ strip from square_eq.symm ▸ W.into (walk_in hw ht))

end Warp

variable {S : Set ℝ} (B : Layout S) (s : S) (W : Warp)
def bent := narrow B s ∘ W.map

theorem bent_ok : Admissible (bent B s W) := W.admissible (narrow_ok B s)

theorem force_cross {X Y : ℝ → ℝ} (hw : Walk X Y) :
    ∃ t ∈ times, bent B s W (X t,Y t) ≤ s.val := by
  have h := W.walk hw
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ 1 by norm_num) h.2.1
    (show B.b s ∈ Icc (W.map (X (-1),Y (-1))).2 (W.map (X 1,Y 1)).2 by
      rw [hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2.1,hw.2.2.2.2.2.1,W.left,W.right]
      exact Ioo_subset_Icc_self (B.centre s))
  have hd := h.2.2.2.2.2.2 t ht
  refine ⟨t,ht,(ceiling B s hd.1 hd.2).trans_eq ?_⟩
  rw [he,B.level]

theorem follow_crest :
    ∃ X Y, Walk X Y ∧ ∀ t ∈ times, bent B s W (X t,Y t) = B.R s t := by
  have h : Walk track id := by
    refine ⟨track_smooth.continuous.continuousOn,continuousOn_id,track_left,rfl,track_right,rfl,?_⟩
    intro t ht
    have ht' : t ∈ strip := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact ⟨(B.crest s).p_in ht',ht'⟩
  refine ⟨_,_,W.flip.walk h,?_⟩
  intro t ht
  change narrow B s (W.map (W.map.symm (track t,t))) = _
  rw [W.map.apply_symm_apply]
  exact narrow_crest B s (h.2.2.2.2.2.2 t ht).2

theorem floors_iff (a : ℝ) : a ∈ floors (bent B s W) ↔ a ≤ s.val := by
  constructor
  · rintro ⟨X,Y,hw,h⟩
    obtain ⟨t,ht,hb⟩ := force_cross B s W hw
    exact (h t ht).trans hb
  intro hh
  obtain ⟨X,Y,hw,h⟩ := follow_crest B s W
  refine ⟨X,Y,hw,?_⟩
  intro t ht
  rw [h t ht]
  exact hh.trans (by rw [← B.level s]; exact (B.crest s).above ht)

theorem bent_pass : bestPass (bent B s W) = s.val :=
  greatest_pass (floors_iff B s W)

theorem bent_descent : Budgets (bent B s W) s.val := by
  intro L
  constructor
  · rintro ⟨X,Y,hw,h⟩
    obtain ⟨t,ht,hb⟩ := force_cross B s W hw
    have hu := includes_drop h ht
    rw [hw.2.2.1,hw.2.2.2.1,(bent_ok B s W).left] at hu
    linarith
  intro h
  obtain ⟨X,Y,hw,he⟩ := follow_crest B s W
  refine ⟨X,Y,hw,?_⟩
  intro n τ hm ha hb
  let F := fun i => B.R s (min (τ i) (B.b s))
  have hr (i : ℕ) (hi : i ≤ n) : τ i ∈ times :=
    ⟨ha ▸ hm (Nat.zero_le i),hb ▸ hm hi⟩
  refine le_trans (b := ∑ i ∈ Finset.range n, (F i - F (i+1))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    have ht := Finset.mem_range.mp hi
    dsimp only
    rw [he _ (hr i ht.le),he _ (hr (i+1) ht)]
    exact (B.crest s).one_step (hr i ht.le) (hr (i+1) ht) (hm (Nat.le_succ i))
  rw [Finset.sum_range_sub']
  unfold F
  rw [ha,hb,min_eq_left (B.centre s).1.le,min_eq_right (B.centre s).2.le,
    B.level,end_at (B.part_near s) (by norm_num)]
  exact h

theorem bent_exclude : choices (Measure.map (bent B s W) ground) ⊆ S := by
  intro a ha
  have hlt := (choices_inside _ ha).2
  obtain ⟨z,hz,he,hg⟩ := reference_critical (bent_ok B s W) ha
  have hg' := W.critical (narrow_smooth B s) hg
  have hi := (W.inside z).mpr hz
  obtain ⟨h1,h2⟩ := critical_row B s hi hg'
  have hap : B.R s (W.map z).2 = a := h1.symm.trans he
  exact hap ▸ B.critical s hi.2 h2 (hap.trans_lt hlt)

end Water.Wrap
