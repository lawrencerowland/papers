import Water.Unspent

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


/-! Distance here is the variation of the map position in the product
metric. This is the larger of the two coordinate movements on each
partition step. It tests finiteness and divergence exactly as Euclidean
length does. -/

variable {f : Plane → ℝ} {R : ℝ} {p : ℝ → Plane}
open scoped NNReal

def limited (f : Plane → ℝ) (a d R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ X Y, Walk X Y ∧ (∀ t ∈ times, a ≤ f (X t,Y t)) ∧
    eVariationOn (fun t => (X t,Y t)) times ≤ ENNReal.ofReal R ∧
      Within (fun t => f (X t,Y t)) d

theorem limited_paid (h : limited f a d R) : paid f a d := by
  obtain ⟨_,X,Y,hw,hi,hv,hb⟩ := h
  exact ⟨X,Y,hw,hi,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv,hb⟩

theorem limited_iff : (∃ R, limited f a d R) ↔ paid f a d := by
  constructor
  · rintro ⟨_,h⟩;exact limited_paid h
  rintro ⟨X,Y,hw,hi,hv,hb⟩
  exact ⟨_,ENNReal.toReal_nonneg,X,Y,hw,hi,(ENNReal.ofReal_toReal hv).symm.le,hb⟩

theorem relax (h : limited f a d R) (ha : b ≤ a) (hd : d ≤ c) (hr : R ≤ r) :
    limited f b c r := by
  obtain ⟨hR,X,Y,hw,hi,hv,hb⟩ := h
  exact ⟨hR.trans hr,X,Y,hw,fun t ht => ha.trans (hi t ht),
    hv.trans (ENNReal.ofReal_le_ofReal hr),fun n τ ho h₀ h₁ => (hb n τ ho h₀ h₁).trans hd⟩

theorem length_bound {L : ℝ≥0} (hl : LipschitzOnWith L p times) :
    eVariationOn p times ≤ ENNReal.ofReal (L*2) := by
  apply iSup_le
  rintro ⟨n,τ,ho,ht⟩
  change ∑ i ∈ Finset.range n, edist (p (τ (i+1))) (p (τ i)) ≤ _
  simp only [edist_dist]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ Finset.range n, L * (τ (i+1) - τ i) := by
      apply Finset.sum_le_sum
      intro i _
      have h := hl.dist_le_mul _ (ht (i+1)) _ (ht i)
      rwa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (ho i.le_succ))] at h
    _ ≤ L * 2 := by
      rw [← Finset.mul_sum,Finset.sum_range_sub]
      exact mul_le_mul_of_nonneg_left (by linarith [(ht 0).1,(ht n).2]) (by positivity)

def pacedRecord (f : Plane → ℝ) (a d R : ℝ) (p : ℝ → frame) : Prop :=
  0 ≤ R ∧ (p (-1)).val = (-1,-1) ∧ (p 1).val = (1,1) ∧
    (∀ t ∈ times, a ≤ f (p t)) ∧
    (∀ s ∈ times, ∀ t ∈ times, dist (p s).val (p t).val ≤ R/2 * dist s t) ∧
    Within (fun t => f (p t)) d

theorem read_record {q : ℝ → frame} (h : pacedRecord f a d R q) :
    limited f a d R := by
  obtain ⟨hR,hl,hr,hi,hv,hb⟩ := h
  let p := fun t => (q t).val
  have h' : LipschitzOnWith ((R/2).toNNReal) p times := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hv _ hs _ ht
  refine ⟨hR,fun t => (p t).1,fun t => (p t).2,?_,hi,?_,hb⟩
  · refine ⟨h'.continuousOn.fst,h'.continuousOn.snd,?_,?_,?_,?_,fun t _ => ?_⟩
    · exact congrArg Prod.fst hl
    · exact congrArg Prod.snd hl
    · exact congrArg Prod.fst hr
    · exact congrArg Prod.snd hr
    exact (show p t ∈ strip ×ˢ strip by rw [square_eq];exact (q t).property)
  have hlen := length_bound h'
  rw [Real.coe_toNNReal _ (by positivity),div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hlen
  exact hlen


theorem record_iff : limited f a d R ↔ ∃ q, pacedRecord f a d R q := by
  refine ⟨?_,fun ⟨_,h⟩ => read_record h⟩
  rintro ⟨hR,X,Y,hw,hi,hv,hb⟩
  obtain ⟨T,ht,hw',hl⟩ := restep hw (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv)
  let p := (fun t => (X t,Y t)) ∘ T
  let c := fun t : ℝ => (projIcc (-1) 1 first_time.2 t).val
  have hm (t : ℝ) : c t ∈ times := (projIcc _ _ first_time.2 t).property
  have he {t} (h : t ∈ times) : c t = t := by
    change t ∈ Icc (-1 : ℝ) 1 at h
    unfold c
    rw [projIcc_of_mem _ h]
  have hc : Retimes c :=
    ⟨fun _ _ => hm _,fun _ _ h => monotone_projIcc _ h,he first_time,he last_time⟩
  let q : ℝ → frame := fun t => ⟨p (c t),walk_in hw' (hm t)⟩
  refine ⟨q,hR,?_,?_,fun t _ => hi _ (ht.maps (hm t)),?_,reprice (reprice hb ht) hc⟩
  · simp [q,p,hc.start,ht.start,hw.2.2.1,hw.2.2.2.1]
  · simp [q,p,hc.finish,ht.finish,hw.2.2.2.2.1,hw.2.2.2.2.2.1]
  intro s hs t ht'
  change dist (p (c s)) (p (c t)) ≤ _
  rw [he hs,he ht']
  have hv' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal hR] at hv'
  refine (hl.dist_le_mul _ hs _ ht').trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  rw [Real.coe_toNNReal _ (by positivity)]
  linarith

end Water.FixedFloor
