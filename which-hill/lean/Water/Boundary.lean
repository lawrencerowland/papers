import Water.Allowance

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


/-! For a continuous family of landscapes, the three constraints on
floor, total descent and length give a closed set, even when they
vary together. Closedness follows by compactness of the product of
squares and the exact finite-partition tests for descent. -/

variable {ι : Type} [TopologicalSpace ι]
variable {F : ι → Plane → ℝ} {A D R : ι → ℝ}

theorem record_closed (hf : Continuous (fun p : ι × Plane => F p.1 p.2))
    (ha : Continuous A) (hd : Continuous D) (hr : Continuous R) :
    IsClosed {w : ι × (ℝ → frame) | pacedRecord (F w.1) (A w.1) (D w.1) (R w.1) w.2} := by
  have ev (s : ℝ) :
      Continuous (fun w : ι × (ℝ → frame) => (w.2 s).val) :=
    continuous_subtype_val.comp ((continuous_apply s).comp continuous_snd)
  have height (s : ℝ) : Continuous (fun w : ι × (ℝ → frame) => F w.1 (w.2 s)) :=
    hf.comp (continuous_fst.prodMk (ev s))
  unfold pacedRecord Within
  simp only [setOf_and,setOf_forall]
  refine (isClosed_le continuous_const (hr.comp continuous_fst)).inter
    ((isClosed_eq (ev (-1)) continuous_const).inter
    ((isClosed_eq (ev 1) continuous_const).inter
    ((isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_le (ha.comp continuous_fst) (height s)).inter
    ((isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun t =>
      isClosed_iInter fun _ => isClosed_le ((ev s).dist (ev t))
        (((hr.comp continuous_fst).div_const 2).mul continuous_const)).inter ?_))))
  refine isClosed_iInter fun n => isClosed_iInter fun τ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le ?_ (hd.comp continuous_fst)
  exact continuous_finset_sum _ fun i _ =>
    ((height (τ i)).sub (height (τ (i+1)))).max continuous_const

theorem closed (hf : Continuous (fun p : ι × Plane => F p.1 p.2))
    (ha : Continuous A) (hd : Continuous D) (hr : Continuous R) :
    IsClosed {u | limited (F u) (A u) (D u) (R u)} := by
  haveI : CompactSpace frame := isCompact_iff_compactSpace.mp frame_compact
  have he : {u | limited (F u) (A u) (D u) (R u)} =
      Prod.fst '' {w : ι × (ℝ → frame) | pacedRecord (F w.1) (A w.1) (D w.1) (R w.1) w.2} := by
    ext u
    rw [mem_setOf_eq,record_iff]
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨(u,q),hq,rfl⟩
    rintro ⟨⟨u,p⟩,h,rfl⟩
    exact ⟨p,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (record_closed hf ha hd hr)


variable {f : Plane → ℝ}

theorem shortest (hf : Continuous f) (h : paid f a d) :
    ∃ r, IsLeast {b | limited f a d b} r := by
  have hc : IsClosed {b | limited f a d b} :=
    closed (F := fun _ : ℝ => f) (hf.comp continuous_snd) continuous_const
      continuous_const continuous_id
  exact ⟨_,hc.isLeast_csInf (limited_iff.mpr h) ⟨0,fun _ h' => h'.1⟩⟩

theorem room_to_spare (hf : Continuous f) (h : ¬ limited f a d r) :
    ∃ e > 0, ¬ limited f (a-e) (d+e) r := by
  have hc : IsClosed {e : ℝ | limited f (a-e) (d+e) r} :=
    closed (F := fun _ : ℝ => f) (hf.comp continuous_snd)
      (continuous_const.sub continuous_id) (continuous_const.add continuous_id) continuous_const
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, ¬ limited f (a-e) (d+e) r :=
    eventually_nhdsWithin_of_eventually_nhds
      (hc.isOpen_compl.mem_nhds (by simpa only [mem_compl_iff,mem_setOf_eq,sub_zero,add_zero]))
  obtain ⟨e,h₁,h₂⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨e,h₂,h₁⟩

/-- A common bound as the tolerance goes to zero works exactly if
there is already a finite route at the exact budget. This holds even
if the floor can be relaxed at the same time. -/
theorem common_bound (hf : Continuous f) :
    (∃ r, ∀ e > 0, limited f (a-e) (d+e) r) ↔ paid f a d := by
  constructor
  · rintro ⟨r,hr⟩
    apply limited_paid (R := r)
    by_contra h
    obtain ⟨e,he,hn⟩ := room_to_spare hf h
    exact hn (hr e he)
  intro h
  obtain ⟨r,hr⟩ := limited_iff.mpr h
  exact ⟨r,fun _ he => relax hr (sub_le_self _ he.le) (le_add_of_nonneg_right he.le) le_rfl⟩

theorem uniform_distance (hf : Continuous f) :
    (∃ r, ∀ e > 0, limited f a (d+e) r) ↔ paid f a d := by
  constructor
  · rintro ⟨r,hr⟩
    exact (common_bound hf).mp
      ⟨r,fun _ he => relax (hr _ he) (sub_le_self _ he.le) le_rfl le_rfl⟩
  intro h
  obtain ⟨r,hr⟩ := limited_iff.mpr h
  exact ⟨r,fun _ he => relax hr le_rfl (le_add_of_nonneg_right he.le) le_rfl⟩

end Water.FixedFloor
