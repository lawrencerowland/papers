import Climb.Journey
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

/-- Candidates recorded at times in the unit interval, on a common compact space. -/
def records (N : Ruler) (f : Plane → ℝ) : Set ((ℝ × ℝ) × (ℝ → frame)) :=
  {p | 2 ≤ p.1.1 ∧ (p.2 0).val = P ∧ (p.2 1).val = Q ∧
    (∀ s t, N.step (p.2 s).val (p.2 t).val ≤ p.1.1*|s-t|) ∧
    Within (fun t => f (p.2 (Down.clock t)).val) p.1.2}

theorem closed_records (N : Ruler) (hf : Continuous f) : IsClosed (records N f) := by
  have ev (x : ℝ) : Continuous (fun p : (ℝ × ℝ) × (ℝ → frame) => (p.2 x).val) :=
    continuous_subtype_val.comp ((continuous_apply x).comp continuous_snd)
  simp only [records,Within,setOf_and,setOf_forall]
  refine (isClosed_le continuous_const continuous_fst.fst).inter
    ((isClosed_eq (ev 0) continuous_const).inter ((isClosed_eq (ev 1) continuous_const).inter
      ((isClosed_iInter fun s => isClosed_iInter fun t => isClosed_le ?_
        (continuous_fst.fst.mul continuous_const)).inter ?_)))
  · exact N.continuous.comp (((ev s).fst.sub (ev t).fst).prodMk ((ev s).snd.sub (ev t).snd))
  refine isClosed_iInter fun n => isClosed_iInter fun τ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le ?_ continuous_fst.snd
  exact continuous_finset_sum _ fun i _ =>
    ((hf.comp (ev (Down.clock (τ i)))).sub (hf.comp (ev (Down.clock (τ (i+1)))))).max
      continuous_const

theorem extract (N : Ruler) (f : Plane → ℝ) :
    {p : ℝ × ℝ | fitsR N f p.1 p.2} = Prod.fst '' records N f := by
  ext ⟨d,b⟩
  constructor
  · intro h
    change fitsR N f d b at h
    have hd := (minimum N h).1
    obtain ⟨T,hT⟩ := h
    let Z (t : ℝ) : frame := ⟨T.go (d*t),T.inside _⟩
    refine ⟨((d,b),Z),⟨hd,?_,?_,?_,T.bill.mpr hT⟩,rfl⟩
    · simp only [Z,mul_zero,T.start]
    · simp only [Z,mul_one,T.stop]
    intro s t
    exact (T.bound (d*s) (d*t)).trans_eq (by rw [← mul_sub,abs_mul,abs_of_nonneg T.nonneg])
  rintro ⟨⟨⟨r,c⟩,Z⟩,h,he⟩
  change (r,c) = (d,b) at he
  cases he
  obtain ⟨hd,h0,h1,hs,hb⟩ := h
  change 2 ≤ d at hd
  have hp : 0 < d := by linarith
  let T : Journey N P Q d :=
    { go := fun t => (Z (t/d)).val
      nonneg := hp.le
      start := by rw [zero_div]; exact h0
      stop := by rw [div_self hp.ne']; exact h1
      inside := fun t => (Z _).property
      speed := by
        intro s t hst
        apply (hs (s/d) (t/d)).trans
        change d * |s/d-t/d| ≤ t-s
        rw [← sub_div,abs_div,abs_of_pos hp,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst),
          mul_div_cancel₀ _ hp.ne'] }
  refine ⟨T,T.bill.mp ?_⟩
  simp only [billedR,T,mul_div_cancel_left₀ _ hp.ne']
  exact hb

theorem closed (N : Ruler) (hf : Continuous f) :
    IsClosed {p : ℝ × ℝ | fitsR N f p.1 p.2} := by
  haveI : CompactSpace frame := isCompact_iff_compactSpace.mp frame_compact
  rw [extract]
  exact isClosedMap_fst_of_compactSpace _ (closed_records N hf)

end Climb.Map
