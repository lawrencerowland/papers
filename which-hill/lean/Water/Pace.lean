import Water.TimeChange

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.FixedFloor
open Paired Paired.Sard

open Last
open Down

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open scoped NNReal

variable {v : ℝ → ℝ} {p : ℝ → Plane}

/-- A global nondecreasing change of time. It fixes both ends,
so a partition of the new walk gives a partition of the old walk. -/
structure Retimes (T : ℝ → ℝ) : Prop where
  maps : MapsTo T times times
  mono : Monotone T
  start : T (-1) = -1
  finish : T 1 = 1

theorem set_pace (hp : ContinuousOn p times)
    (hd : ∀ x ∈ times, ∀ y ∈ times, x ≤ y → dist (p x) (p y) ≤ v y-v x)
    (h₀ : v (-1) = 0) (h₁ : 0 < v 1) :
    ∃ T, Retimes T ∧ LipschitzOnWith (v 1/2).toNNReal (p ∘ T) times := by
  have hm : MonotoneOn v times := fun s hs t ht hst =>
    sub_nonneg.mp (dist_nonneg.trans (hd s hs t ht hst))
  let scale := fun t : ℝ => v 1*(t+1)/2
  have ha : scale (-1) = v (-1) := by simp [scale,h₀]
  have hb : scale 1 = v 1 := by unfold scale;ring
  have ho : StrictMono scale := by
    intro s t h
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith : s+1 < t+1) h₁)
      (by norm_num)
  have hcut (t : times) : ∃ x, cutAt v (scale t) x ∧
      ((t : ℝ) = -1 → x = -1) ∧ ((t : ℝ) = 1 → x = 1) := by
    by_cases h : (t : ℝ) = -1
    · rw [h,ha]
      refine ⟨-1,⟨first_time,subset_closure ⟨first_time,le_rfl⟩,
        subset_closure ⟨first_time,le_rfl⟩⟩,fun _ => rfl,?_⟩
      norm_num
    by_cases e : (t : ℝ) = 1
    · rw [e,hb]
      refine ⟨1,⟨last_time,subset_closure ⟨last_time,le_rfl⟩,
        subset_closure ⟨last_time,le_rfl⟩⟩,?_,fun _ => rfl⟩
      norm_num
    obtain ⟨x,hx⟩ := cuts (v := v) (a := scale t)
      ⟨ha ▸ ho.monotone t.property.1,hb ▸ ho.monotone t.property.2⟩
    exact ⟨x,hx,fun k => (h k).elim,fun k => (e k).elim⟩
  choose W hw hl hr using hcut
  have hw' : Monotone W := monotone_iff_forall_lt.mpr fun s t h =>
    ordered hm (ho (show (s : ℝ) < t from h)) (hw s) (hw t)
  have h : (-1 : ℝ) ≤ 1 := first_time.2
  let T := W ∘ projIcc _ _ h
  have ht (t : ℝ) (h' : t ∈ times) : cutAt v (scale t) (T t) := by
    rw [show T t = W ⟨t,h'⟩ by simp only [T,Function.comp_apply,projIcc_of_mem h h']]
    exact hw ⟨t,h'⟩
  refine ⟨T,⟨fun _ h' => (ht _ h').1,hw'.comp (monotone_projIcc _),
    hl _ (by simp),hr _ (by simp)⟩,?_⟩
  have hlip (s : ℝ) (hs : s ∈ times) (t : ℝ) (ht' : t ∈ times) (hst : s < t) :
      dist (p (T s)) (p (T t)) ≤ (v 1/2).toNNReal * dist s t := by
    rw [Real.coe_toNNReal _ (by positivity),dist_comm s,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hst.le)]
    exact (paced hp hd (ho hst) (ht _ hs) (ht _ ht')).trans_eq (by unfold scale;ring)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht'
  rcases lt_trichotomy s t with hst|rfl|hst
  · exact hlip _ hs _ ht' hst
  · simp
  rw [dist_comm,dist_comm s]
  exact hlip _ ht' _ hs hst


theorem rectifiable_change (hp : ContinuousOn p times)
    (hv : BoundedVariationOn p times) (he : p (-1) ≠ p 1) :
    ∃ T, Retimes T ∧
      LipschitzOnWith ((eVariationOn p times).toReal/2).toNNReal (p ∘ T) times := by
  let v := variationOnFromTo p times (-1)
  have hd (x) (hx : x ∈ times) (y) (hy : y ∈ times) (h : x ≤ y) :
      dist (p x) (p y) ≤ v y-v x := by
    have ha := variationOnFromTo.add hv.locallyBoundedVariationOn first_time hx hy
    have hu : BoundedVariationOn p (times ∩ Icc x y) := hv.mono inter_subset_left
    rw [show v y = v x + variationOnFromTo p times x y from ha.symm,
      add_sub_cancel_left,variationOnFromTo.eq_of_le _ _ h]
    exact hu.dist_le ⟨hx,le_rfl,h⟩ ⟨hy,h,le_rfl⟩
  have hl : v (-1) = 0 := variationOnFromTo.self _ _ _
  have hr : v 1 = (eVariationOn p times).toReal := by
    rw [show v 1 = _ from variationOnFromTo.eq_of_le _ _ first_time.2]
    simp only [times,inter_self]
  have hz := (dist_pos.mpr he).trans_le (hd _ first_time _ last_time first_time.2)
  rw [hl,sub_zero] at hz
  rw [← hr]
  exact set_pace hp hd hl hz

variable {X Y T g : ℝ → ℝ} {K : ℝ≥0}

theorem rewalk (hw : Walk X Y) (ht : Retimes T)
    (hl : LipschitzOnWith K ((fun t => (X t,Y t)) ∘ T) times) :
    Walk (X ∘ T) (Y ∘ T) := by
  refine ⟨hl.continuousOn.fst,hl.continuousOn.snd,?_,?_,?_,?_,
    fun _ h => hw.2.2.2.2.2.2 _ (ht.maps h)⟩
  · simpa only [Function.comp_apply,ht.start] using hw.2.2.1
  · simpa only [Function.comp_apply,ht.start] using hw.2.2.2.1
  · simpa only [Function.comp_apply,ht.finish] using hw.2.2.2.2.1
  simpa only [Function.comp_apply,ht.finish] using hw.2.2.2.2.2.1

theorem reprice (hb : Within g d) (ht : Retimes T) : Within (g ∘ T) d := by
  intro n τ hm h₀ h₁
  exact hb n (T ∘ τ) (ht.mono.comp hm) (by simp [h₀,ht.start]) (by simp [h₁,ht.finish])

theorem restep (hw : Walk X Y) (hv : BoundedVariationOn (fun t => (X t,Y t)) times) :
    ∃ T, Retimes T ∧ Walk (X ∘ T) (Y ∘ T) ∧
    LipschitzOnWith ((eVariationOn (fun t => (X t,Y t)) times).toReal/2).toNNReal
      ((fun t => (X t,Y t)) ∘ T) times := by
  have he : (X (-1),Y (-1)) ≠ (X 1,Y 1) := by
    simp [hw.2.2.1,hw.2.2.2.2.1];norm_num
  obtain ⟨T,ht,hl⟩ := rectifiable_change (hw.1.prodMk hw.2.1) hv he
  exact ⟨T,ht,rewalk hw ht hl,hl⟩

end Water.FixedFloor
