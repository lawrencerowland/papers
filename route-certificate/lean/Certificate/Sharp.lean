import Certificate.Packing

noncomputable section
open Set TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
open MeasureTheory
open scoped ENNReal
namespace Route
namespace Bands

variable {F : Menu} {f h : Plane → ℝ} {N : Ruler} {x y : Pair} {shop : Shop}
variable {a b c d m q α L M R r : ℝ} {i j k t : ℕ}
open Filter Topology

/-- Widths that have to be lost even with the entire finite route table.
We can require measured lengths in [m,M] and all ascent intervals above 400. -/
def losses (α m M R : ℝ) : Set ℝ :=
  {v | ∃ F : Menu, F.Finite ∧ F.Nonempty ∧
    (∀ x ∈ F, m ≤ x.1 ∧ x.1 ≤ M ∧ 400 ≤ x.2-α*x.1) ∧
    volume.real (impossible F α M R) = v}

theorem lower_example (ha : 0 < α) (hM : 0 < M) (hr : 1 < R) (hr' : R < r)
    (hm : m*r^k ≤ M) (wide : M ≤ m*R^(k+1)) :
    ∃ v ∈ losses α m M R, 2*α*total M r k ≤ v := by
  obtain ⟨hf,hne,hh⟩ := options ha hM (hr.trans hr') hm
  have hf' := (cap_impossible hf ha hM (by linarith : 0 < R)
    (fun _ hx => (hh _ hx).1) wide).1
  refine ⟨_,⟨_,hf,hne,hh,rfl⟩,?_⟩
  rw [← width_doubt ha hM (hr.trans hr') k]
  apply measureReal_mono _ hf'
  intro b hb
  obtain ⟨i,hi⟩ := mem_iUnion.mp hb
  obtain ⟨hj,hu⟩ := mem_iUnion.mp hi
  exact no_answer ha hM hr hr' (Finset.mem_range.mp hj) hu

theorem near_factor (ha : 0 < α) (hM : 0 < M) (hr : 1 < R)
    (small : m*R^k < M) (wide : M ≤ m*R^(k+1))
    (lt : a < 2*α*total M R k) :
    ∃ v ∈ losses α m M R, a < v := by
  have hc : ContinuousAt (fun r => m*r^k) R := by fun_prop
  have hR : R ≠ 0 := by linarith
  have ht : ContinuousAt (fun r => 2*α*total M r k) R := by
    unfold total reach
    fun_prop (disch:=positivity)
  have hn : ∀ᶠ r in 𝓝[>] R, m*r^k < M := (hc.eventually (gt_mem_nhds small)).filter_mono
    nhdsWithin_le_nhds
  have hu : ∀ᶠ r in 𝓝[>] R, a < 2*α*total M r k :=
    (ht.eventually (lt_mem_nhds lt)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr',h₁,h₂⟩ := (eventually_mem_nhdsWithin.and (hn.and hu)).exists
  obtain ⟨v,hv,he⟩ := lower_example ha hM hr hr' h₁.le wide
  exact ⟨v,hv,h₂.trans_le he⟩

/-- The finite geometric sum is the exact least upper bound, including
the off-by-one case when M/m is an integral power of R. -/
theorem sharp (ha : 0 < α) (hM : 0 < M) (hr : 1 < R)
    (small : m*R^k < M) (wide : M ≤ m*R^(k+1)) :
    IsLUB (losses α m M R) (2*α*total M R k) := by
  constructor
  · rintro _ ⟨F,hF,_,hh,rfl⟩
    exact (cap_impossible hF ha hM (by linarith) (fun x hx => (hh x hx).1) wide).2
  intro a ha'
  by_contra! h
  obtain ⟨v,hv,ht⟩ := near_factor ha hM hr small wide h
  exact (not_le.mpr ht) (ha' hv)

end Bands
end Route
