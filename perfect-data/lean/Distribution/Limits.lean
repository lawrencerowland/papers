import Distribution.Risk
open Filter MeasureTheory Set Topology Metric Paired
noncomputable section
namespace Distribution
open Missing Paired.Sard

variable {E : Set ℝ} {P : Plan E} {s : ℝ} {μ : Measure ℝ}

/-- Regular values satisfy the asymmetric small-band test. We use the
hollow estimate with an empty exceptional level set near a summit. -/
theorem sparse_regular {f : Plane → ℝ} (hf : Admissible f)
    (hs : s < 800)
    (reg : ∀ p ∈ frame, f p = s → fderiv ℝ f p ≠ 0) :
    sparseAt (Measure.map f ground) s := by
  let z : Plane := (1,1)
  have ho : IsOpen {q : Plane | s + 1 * (q.2-z.2)^2 < f q} :=
    isOpen_lt (by fun_prop) hf.smooth.continuous
  have hz : s + 1 * (z.2-z.2)^2 < f z := by simpa [z,hf.right]
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  exact hollow_sparse hf (fun p hp he hd => (reg _ hp he hd).elim) hR one_pos
    (fun _ h => le_of_lt (hb h))

/-- All absent interior passes, including the exceptional critical value,
satisfy the same test for the constructed survey. -/
theorem missing_sparse (W : Cut P) (hs : s ∈ Ioo (0:ℝ) 800)
    (hne : s ∉ choices (Measure.map W.hill ground)) :
    sparseAt (Measure.map W.hill ground) s := by
  by_cases h : s = P.m
  · subst s
    exact W.sparse
  apply sparse_regular W.admissible hs.2
  intro q hq he hd
  have hi : q ∈ Sard.inner := by_contra
    (fun hn => hs.1.ne' (he.symm.trans (W.admissible.rim q hq hn)))
  apply hne
  rw [all_cuts W]
  exact ⟨he ▸ (W.critical_heights hi hd (he.trans_lt hs.2)).1,h⟩

/-- A single bound for all approximating hills. Only pointwise convergence
of the tails is needed, so this also covers total variation convergence. -/
def boundedLimit (μ : Measure ℝ) (s : ℝ) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∃ F : ℕ → Plane → ℝ,
    (∀ n, LocalTerrain (F n) ∧ bounded (F n) H) ∧
    Tendsto (fun n => bestPass (F n)) atTop (𝓝 s) ∧
    ∀ z, Tendsto (fun n => aboveArea (F n) z) atTop (𝓝 (μ.real (Ioi z)))

theorem sparse_no_limit [IsFiniteMeasure μ] (hs : s ∈ Ioo (0:ℝ) 800)
    (h : sparseAt μ s) : ¬ boundedLimit μ s := by
  rintro ⟨H,hH,F,hf,hp,ht⟩
  obtain ⟨l,_,u,_,η,hη,δ,hδ,hgap⟩ := two_readings hs h hH one_pos
  obtain ⟨n,hp',hl,hu⟩ := ((Metric.tendsto_nhds.mp hp δ hδ).and
    ((Metric.tendsto_nhds.mp (ht l) η hη).and (Metric.tendsto_nhds.mp (ht u) η hη))).exists
  rw [Real.dist_eq] at hp' hl hu
  obtain ⟨q,hq,hbad⟩ := hgap _ (hf n).1 hp' hl.le hu.le
  exact (not_lt_of_ge ((hf n).2 q hq)) hbad

theorem exact_limit (h : s ∈ choices μ) : boundedLimit μ s := by
  rw [neighbourhood_choices] at h
  obtain ⟨f,hf,rfl,rfl⟩ := h
  obtain ⟨H,hH,hb⟩ := has_bound hf
  exact ⟨H,hH,fun _ => f,fun _ => ⟨hf,hb⟩,tendsto_const_nhds,
    fun _ => tendsto_const_nhds⟩

/-- A common finite Hessian bound recovers exactly the attainable
interior passes, even when both data and answers vary. -/
theorem recovered_survey (hc : IsCompact E) (hn : E.Nontrivial)
    (hb : E ⊆ Ioo (0:ℝ) 800) (hz : BoxZero E) :
    ∃ μ : Measure ℝ, choices μ = E \ {sInf E} ∧
      ∀ s ∈ Ioo (0:ℝ) 800, boundedLimit μ s ↔ s ∈ choices μ := by
  obtain ⟨P⟩ := has_plan ⟨hc,hn.nonempty,hb,hz⟩ hn
  obtain ⟨W,_⟩ := cut_for P (show P.M ∈ E \ {P.m} from ⟨P.last.1,P.gap.ne'⟩)
  letI := ground_finite
  refine ⟨Measure.map W.hill ground,by rw [P.first.csInf_eq,all_cuts W],fun s hs =>
    ⟨?_,exact_limit⟩⟩
  intro h
  by_contra hn'
  exact sparse_no_limit hs (missing_sparse W hs hn') h

end Distribution
