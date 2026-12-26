import Water.Trip

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Water.Detour
open Paired Paired.Sard

variable {K J : Set Plane} {p q r : Plane} {s t d e a b c : ℝ} {f : Plane → ℝ}

/-! Closedness of the joint height and time test. Work in a compact
product of copies of the square. Evaluate only at fixed times. -/

def record (f : Plane → ℝ) (w : (ℝ × ℝ) × (ℝ → frame)) :=
  0 ≤ w.1.2 ∧ (w.2 0).val = P ∧ (∀ t, w.1.1 ≤ f (w.2 t)) ∧
    (∀ s t, span (w.2 s) (w.2 t) ≤ |s-t|) ∧
    (∀ s, span (w.2 s) Q ≤ |s-w.1.2|)

theorem record_closed (hf : Continuous f) :
    IsClosed {w | record f w} := by
  have ev (s : ℝ) :
      Continuous (fun w : (ℝ × ℝ) × (ℝ → frame) => (w.2 s).val) :=
    continuous_subtype_val.comp ((continuous_apply s).comp continuous_snd)
  unfold record
  simp only [setOf_and,setOf_forall]
  refine (isClosed_le continuous_const continuous_fst.snd).inter
    ((isClosed_eq (ev 0) continuous_const).inter
    ((isClosed_iInter fun s => isClosed_le continuous_fst.fst (hf.comp (ev s))).inter
    ((isClosed_iInter fun s => isClosed_iInter fun t => isClosed_le ?_ continuous_const).inter
     (isClosed_iInter fun s => isClosed_le ?_ ?_))))
  · unfold span
    exact (((ev s).fst.sub (ev t).fst).abs).add (((ev s).snd.sub (ev t).snd).abs)
  · unfold span
    exact (((ev s).fst.sub continuous_const).abs).add (((ev s).snd.sub continuous_const).abs)
  fun_prop

theorem book (hf : Continuous f) : IsClosed {x : ℝ × ℝ | crosses f x.1 x.2} := by
  haveI : CompactSpace frame := isCompact_iff_compactSpace.mp frame_compact
  have he : {x : ℝ × ℝ | crosses f x.1 x.2} = Prod.fst '' {w | record f w} := by
    ext x
    constructor
    · rintro ⟨T⟩
      refine ⟨(x,fun t => ⟨T.go t,(T.inside t).1⟩),?_,rfl⟩
      exact ⟨T.nonneg,T.start,fun t => (T.inside t).2,T.bound,
        fun t => by simpa only [T.stop] using T.bound t x.2⟩
    rintro ⟨⟨y,Z⟩,⟨hd,hp,hh,hm,he⟩,rfl⟩
    refine ⟨⟨fun t => (Z t).val,hd,hp,?_,fun t => ⟨(Z t).property,hh t⟩,?_⟩⟩
    · have h := he y.2
      simp only [sub_self,abs_zero] at h
      exact span_zero.mp (h.antisymm (span_nn _ _))
    intro s t ht
    exact (hm s t).trans_eq (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)])
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (record_closed hf)

theorem longer (h : crosses f a d) (hd : d ≤ e) : crosses f a e :=
  h.elim fun T => slow T hd

theorem lower (h : crosses f a d) (ha : b ≤ a) : crosses f b d := by
  obtain ⟨T⟩ := h
  exact ⟨⟨T.go,T.nonneg,T.start,T.stop,fun t =>
    ⟨(T.inside t).1,ha.trans (T.inside t).2⟩,T.speed⟩⟩

def LeastTime (f : Plane → ℝ) (a d : ℝ) := ∀ e : ℝ, crosses f a e → d ≤ e

theorem fastest (hf : Continuous f) (he : ∃ b, crosses f a b) :
    ∃ d, crosses f a d ∧ LeastTime f a d := by
  have hc : IsClosed {b | crosses f a b} :=
    (book hf).preimage (continuous_const.prodMk continuous_id)
  have hs := hc.isLeast_csInf he
    ⟨0,fun _ h => h.elim fun T => T.nonneg⟩
  exact ⟨_,hs.1,fun _ h => hs.2 h⟩

theorem known (hf : Admissible f) (ha : a < bestPass f) :
    ∃ d, crosses f a d := by
  obtain ⟨d,hd,X,Y,hw,hb,⟨k,hk⟩,_⟩ := Down.almost hf (show 800-bestPass f < 800-a by linarith)
  let γ := fun t => (X t,Y t)
  have hi (t) (ht : t ∈ times) : γ t ∈ dry f a := by
    have h := includes_drop hb ht
    simp only [hw.2.2.1,hw.2.2.2.1,hf.left] at h
    exact ⟨walk_in hw ht,by unfold γ;linarith⟩
  have he := clock (by norm_num : (-1:ℝ) ≤ 1) hi
    (show ContinuousOn (fun t : ℝ => 2*k*t) times by fun_prop) (by
      intro x hx y hy h
      have hh := hk.dist_le_mul x hx y hy
      rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hh
      exact (span_le _ _).trans (show 2*dist (γ x) (γ y) ≤ _ by unfold γ;linarith))
  rw [show γ (-1) = P by simp [γ,P,hw.2.2.1,hw.2.2.2.1],
    show γ 1 = Q by simp [γ,Q,hw.2.2.2.2.1,hw.2.2.2.2.2.1]] at he
  exact ⟨_,he⟩

end Water.Detour
