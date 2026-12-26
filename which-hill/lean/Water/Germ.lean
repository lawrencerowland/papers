import Water.Profiles

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! What a whole profile measures. The track can double back.
Profiles agree near the start if they agree on some initial interval
of positive length, which is allowed to depend on the two frames. -/

variable {p : ℝ → Plane} {s : ℝ}

def enters (p : ℝ → Plane) : Prop :=
  ContinuousOn p (Icc (0:ℝ) 1) ∧ MapsTo p (Icc (0:ℝ) 1) frame ∧ p 0 = (0,0) ∧
  ∀ d > (0:ℝ), ∃ r ∈ Ioo (0:ℝ) d, 0 < (p r).1

def agrees (p : ℝ → Plane) (f g : Plane → ℝ) : Prop :=
  ∃ d ∈ Ioc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) d, f (p r) = g (p r)

theorem close (h : enters p) (ha : 0 < a) :
    ∃ d ∈ Ioc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) d, |(p r).1| < a ∧ |(p r).2| < a := by
  obtain ⟨b,hb,hs⟩ := Metric.continuousWithinAt_iff.mp
    (h.1 (x := 0) ⟨le_rfl,zero_le_one⟩) a ha
  refine ⟨min 1 (b/2),⟨by positivity,min_le_left ..⟩,fun r hr => ?_⟩
  have ht := hs (Icc_subset_Icc_right (min_le_left ..) hr)
    (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hr.1];linarith [hr.2.trans (min_le_right ..)])
  rw [h.2.2.1,Prod.dist_eq,Real.dist_eq,Real.dist_eq] at ht
  simpa only [sub_zero,max_lt_iff] using ht

theorem sees (h : enters p) (hd : d ∈ Ioc (0:ℝ) 1) (ha : 0 < a) :
    ∃ b > (0:ℝ), ∀ x ∈ Ioo (0:ℝ) b, ∃ r ∈ Icc (0:ℝ) d,
      (p r).1 = x ∧ |(p r).2| < a := by
  obtain ⟨c,hc,hh⟩ := close h ha
  obtain ⟨z,hz,hp⟩ := h.2.2.2 _ (lt_min hd.1 hc.1)
  obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp hz.2
  have hi := intermediate_value_Icc hz.1.le
    (h.1.fst.mono (Icc_subset_Icc_right (hz₁.le.trans hd.2)))
  refine ⟨_,hp,fun x hx => ?_⟩
  obtain ⟨r,hr,he⟩ := hi (show x ∈ Icc (p 0).1 (p z).1 from
    ⟨by rw [h.2.2.1];exact hx.1.le,hx.2.le⟩)
  exact ⟨r,Icc_subset_Icc_right hz₁.le hr,he,(hh _ (Icc_subset_Icc_right hz₂.le hr)).2⟩

theorem uncut (t : ℝ) :
    ∃ d > (0:ℝ), ∀ q : Plane, q.1 < d → film t q = landscape (Compass.index t) q := by
  rcases le_or_gt t 0 with ht|ht
  · rw [opening ht,Compass.index,if_neg ht.not_gt]
    exact ⟨1,one_pos,fun _ _ => rfl⟩
  exact ⟨t,ht,fun _ h => Compass.full h ht⟩

theorem same_strip (he : Compass.index t = Compass.index s) :
    ∃ d > (0:ℝ), ∀ q : Plane, q.1 < d → film t q = film s q := by
  obtain ⟨a,ha,ht⟩ := uncut t
  obtain ⟨b,hb,hs⟩ := uncut s
  refine ⟨min a b,lt_min ha hb,fun q h => ?_⟩
  rw [ht q (lt_min_iff.mp h).1,hs q (lt_min_iff.mp h).2,he]

theorem separate_track (h : enters p) (hs : Compass.index t < Compass.index s) :
    ¬ agrees p (film t) (film s) := by
  obtain ⟨a,ha,ht⟩ := uncut t
  obtain ⟨b,hb,hs'⟩ := uncut s
  obtain ⟨e,he,hw⟩ := different (index_range t) (index_range s) hs
  rintro ⟨d,hd,hf⟩
  obtain ⟨z,hz,hp⟩ := sees h hd he
  obtain ⟨k,hk,hk',hj⟩ := hw (min z (min a b))⁻¹
  have hpos : 0 < k := by linarith
  have hx := (inv_lt_comm₀ hpos (lt_min hz (lt_min ha hb))).mpr hk
  obtain ⟨hz',ha',hb'⟩ : k⁻¹ < z ∧ k⁻¹ < a ∧ k⁻¹ < b := by
    simpa only [lt_min_iff] using hx
  obtain ⟨r,hr,hx',hy⟩ := hp _ ⟨inv_pos.mpr hpos,hz'⟩
  apply hj _ hy
  rw [← hx',Prod.mk.eta,← ht _ (hx'.trans_lt ha'),← hs' _ (hx'.trans_lt hb')]
  exact hf r hr

theorem recover (h : enters p) (t s : ℝ) :
    agrees p (film t) (film s) ↔ Compass.index t = Compass.index s := by
  constructor
  · intro ha
    apply le_antisymm
    · apply le_of_not_gt
      intro he
      apply separate_track h he
      obtain ⟨d,hd,heq⟩ := ha
      exact ⟨d,hd,fun r hr => (heq r hr).symm⟩
    · exact le_of_not_gt (fun he => separate_track h he ha)
  intro he
  obtain ⟨a,ha,hg⟩ := same_strip he
  obtain ⟨d,hd,hp⟩ := close h ha
  exact ⟨d,hd,fun r hr => hg _ (lt_of_le_of_lt (le_abs_self _) (hp _ hr).1)⟩


theorem profile (h : enters p) (t s : ℝ) :
    (agrees p (film t) (film s) ↔ Compass.index t = Compass.index s) ∧
    (agrees p (film t) (film s) → ∀ C F D J : Prop,
      answers (film t) C F D J ↔ answers (film s) C F D J) := by
  refine ⟨recover h t s,fun he C F D J => ?_⟩
  rw [classification,classification,(recover h t s).mp he]

theorem straight : enters (fun r => (r,0)) := by
  refine ⟨by fun_prop,?_,rfl,?_⟩
  · intro x hx
    rw [← square_eq]
    change x ∈ strip ∧ (0:ℝ) ∈ strip
    exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,by norm_num [strip]⟩
  · intro d hd
    exact ⟨d/2,⟨by linarith,by linarith⟩,by dsimp;linarith⟩

/-- Distinct terrains, and not just different parameter values
for the same terrain, can agree throughout an open strip containing
the join. Both examples differ from the opening hill. -/
theorem different_hills {C F D J : Prop} (ha : possible C F D J) (hb : 0 < b) :
    ∃ t ∈ Ioo (0:ℝ) b, ∃ s ∈ Ioo (0:ℝ) t,
      film t ≠ reference ∧ film s ≠ reference ∧
      (∃ q ∈ frame, film t q ≠ film s q) ∧
      (∃ d > (0:ℝ), ∀ q : Plane, q.1 < d → film t q = film s q) ∧
      Compass.index t = Compass.index s ∧
      answers (film t) C F D J ∧ answers (film s) C F D J := by
  obtain ⟨t,ht,ht',h⟩ := changed_frames hb C F D J ha
  obtain ⟨n,q,hq,hq'⟩ := (detects t).mp ht'
  have hp := (Compass.changed hq').1
  obtain ⟨s,hs,he⟩ := all_settings (index_range t) (lt_min ht.1 (half_pos hp))
  have hi : Compass.index t = Compass.index s := by
    rw [show Compass.index s = Movie.setting s from if_pos hs.1,he]
  have hd : film s ≠ reference := by
    rw [Ne,reference_iff,← hi,← reference_iff]
    exact ht'
  refine ⟨t,ht,s,⟨hs.1,(lt_min_iff.mp hs.2).1⟩,ht',hd,
    ⟨q,((batch_spec n).2.1 _ hq).1,?_⟩,same_strip hi,hi,h,?_⟩
  · intro heq
    exact ((lt_min_iff.mp hs.2).2.not_ge (Compass.changed (heq ▸ hq')).2.le)
  · rwa [classification,← hi,← classification]

end Water.Track
