import Water.TurnOverlap

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! No choice of one more column of spot heights settles even
the continuous walking question after this particular reading. -/

def opposite (k x : ℝ) : Prop :=
  ∃ r ∈ season, ∃ s ∈ season, 99+allowance k ≤ readingAt r ∧
    readingAt r < 199/2 ∧ 199/2 < readingAt s ∧
    ∀ y, film (moment k r) (x,y) = film (moment k s) (x,y)

theorem outer_column (hk : Window k) (hx : x ≤ 0 ∨ 2*moment k 12 ≤ x) :
    opposite k x := by
  have hf (r : ℝ) (h : r ∈ Icc (1:ℝ) 12) (y : ℝ) :
      film (moment k r) (x,y) = landscape 99 (x,y) := by
    have hp := (moment_bounds hk (show r ∈ season from ⟨h.1,by linarith [h.2]⟩)).1
    rw [plays hp]
    rcases hx with he|he
    · exact (left_view _ _ he y).1
    have hh : moment k r ≤ moment k 12 := by
      rcases h.2.eq_or_lt with e|e
      · rw [e]
      exact (moment_later hk (by norm_num) e).le
    rw [narrow,away hp (show 2*moment k r ≤ x by linarith)]
  obtain ⟨r,hr,he⟩ := (sample_turn (by norm_num : (99.25:ℝ) ∈ Icc 97 100)).1
  obtain ⟨s,hs,hg⟩ := (sample_turn (by norm_num : (99.75:ℝ) ∈ Icc 97 100)).1
  exact ⟨r,⟨hr.1,by linarith [hr.2]⟩,s,⟨hs.1,by linarith [hs.2]⟩,
    by linarith [(has_allowance hk).2],by linarith,by linarith,
    fun y => (hf r hr y).trans (hf s hs y).symm⟩

theorem middle_column (hk : Window k)
    (hx : moment k firstEdge < x) (hx' : x < 2*moment k 12) : opposite k x := by
  obtain ⟨r,hr,s,hs,hu,hv,h₁,he⟩ := find_overlap hk hx hx'
  refine ⟨r,hr,s,hs,hu.le,hv,h₁,fun y => ?_⟩
  have h (b : ℝ) (hb : b ∈ season) :
      film (moment k b) (x,y) = landscape (99+factor k x b) (x,y) := by
    rw [plays (moment_bounds hk hb).1,hk.dial,narrow,tune,moment,div_inv_eq_mul]
    rfl
  rw [h r hr,h s hs,he]

theorem inner_column (hk : Window k) (hx : 0 < x)
    (hx' : x ≤ moment k firstEdge) : opposite k x := by
  have hb : 1000 < x⁻¹ := by
    have hh := hx'.trans_lt (moment_bounds hk first_range).2
    exact hk.big.trans ((lt_inv_comm₀ (by linarith [hk.big]) hx).mpr hh)
  have make (a : ℝ) (ha : 99 ≤ a) (ha' : a ≤ 99.75) :
      ∃ r ∈ season, a ≤ readingAt r ∧ readingAt r ≤ a+1/10 ∧
        ∀ y, film (moment k r) (x,y) = Last.hill 0 (x,y) := by
    have hi := inv_pos.mpr hx
    obtain ⟨b,⟨h₁,h₂⟩,hh⟩ := node_near (v := 100) (by norm_num)
      (show 0 ≤ a*x⁻¹/100 from div_nonneg (mul_nonneg (by linarith) hi.le) (by norm_num))
    let u := b*100/x⁻¹
    have hu : a ≤ u := (le_div_iff₀ hi).mpr (by linarith)
    have hv : u ≤ a+1/10 := (div_le_iff₀ hi).mpr (by linarith)
    have hg : sin (u*x⁻¹) = 0 := by rw [show u*x⁻¹=b*100 from div_mul_cancel₀ _ hi.ne',hh]
    obtain ⟨r,hr,hr',he⟩ := (sample_turn (show u ∈ Icc (97:ℝ) 100 from
      ⟨by linarith,by linarith⟩)).2
    refine ⟨r,hr,by linarith,by linarith,fun y => ?_⟩
    have hp := (moment_bounds hk hr).1
    have hm := hx'.trans_lt (moment_later hk hr.2 hr')
    rw [Compass.full (p := (x,y)) hm hp,moment_dial hk hr,he,SixCases.right (ha.trans hu),
      Thread.fibre,Thread.setting,Thread.wave,hg,mul_zero,arcsin_zero,zero_mul]
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := make 99.25 (by norm_num) (by norm_num)
  obtain ⟨s,hs,h₄,_,h₅⟩ := make 99.75 (by norm_num) (by norm_num)
  exact ⟨r,hr,s,hs,by linarith [(has_allowance hk).2],by linarith,by linarith,
    fun y => (h₃ y).trans (h₅ y).symm⟩


theorem any_column (hk : Window k) (x : ℝ) : opposite k x := by
  rcases le_or_gt x 0 with hx|hx
  · exact outer_column hk (Or.inl hx)
  rcases le_or_gt x (moment k firstEdge) with h|h
  · exact inner_column hk hx h
  rcases lt_or_ge x (2*moment k 12) with h'|h'
  · exact middle_column hk h h'
  exact outer_column hk (Or.inr h')

theorem tells (t : ℝ) :
    (400 ∈ floors (film t) ↔ Compass.index t ≤ 199/2) ∧
    (Thread.finiteAt (film t) 400 ↔ Compass.index t ∈ Ico (98:ℝ) (199/2)) := by
  have hh := (classification t (400 ∈ floors (film t)) (Thread.finiteAt (film t) 400)
    (feasible (film t) 400) (Together.both (film t))).mp
      ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩
  exact ⟨hh.1.symm.trans (continuous_case _),hh.2.1.symm.trans (finite_case _)⟩

/-- The same observed point and the same exact changed height are
given before the surveyor chooses a column. Whatever that choice,
two possible frames agree on the entire column. One admits a finite
dry walk, the other admits no continuous dry walk. -/
theorem one_fails (hb : 0 < b) :
    ∃ p ∈ frame, ∃ z < reference p, ∀ x : ℝ,
      ∃ t ∈ Ioo (0:ℝ) b, ∃ s ∈ Ioo (0:ℝ) b, film t p = z ∧ film s p = z ∧
        (∀ y : ℝ, film t (x,y) = film s (x,y)) ∧
        400 ∈ floors (film t) ∧ Thread.finiteAt (film t) 400 ∧ 400 ∉ floors (film s) := by
  obtain ⟨k,hk,h⟩ := window b⁻¹
  have hi := inv_pos.mpr hb
  have hj : k⁻¹ < b := (inv_lt_comm₀ (hi.trans hk) hb).mpr hk
  have hp := (has_allowance h).1
  obtain ⟨p,hm,hl,hp'⟩ := one_discrepancy h hp
  refine ⟨p,hm,_,hl,fun x => ?_⟩
  obtain ⟨r,hr,s,hs,ha,hu,hv,he⟩ := any_column h x
  have ht (a : ℝ) (h₁ : a ∈ season) : moment k a ∈ Ioo (0:ℝ) b :=
    ⟨(moment_bounds h h₁).1,(moment_bounds h h₁).2.trans hj⟩
  refine ⟨_,ht r hr,_,ht s hs,hp' r hr ha,hp' s hs (by linarith [(has_allowance h).2]),
    he,?_,?_,?_⟩
  · rw [(tells _).1,moment_dial h hr];exact hu.le
  · rw [(tells _).2,moment_dial h hr];exact ⟨by linarith,hu⟩
  exact fun hc => hv.not_ge (by rwa [← moment_dial h hs,← (tells _).1])

end Water.Track
