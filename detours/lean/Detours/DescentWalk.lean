import Detours.DipCompression

noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Descent

variable {d B δ : ℝ} {f : Plane → ℝ}

/-- The same sum-of-coordinates ruler and the original partition test.
    No additional floor condition. -/
def fits (f : Plane → ℝ) (d B : ℝ) :=
  ∃ T : Trip frame P Q d, Within (fun t => f (T.go (d * Down.clock t))) B

def D (f : Plane → ℝ) (δ : ℝ) :=
  sInf {d | fits f d (800 - bestPass f + δ)}

theorem fits_iff : fits f d B ↔ Can f P Q d B := by
  constructor
  · rintro ⟨T,hT⟩
    have h : 0 < d := lt_of_lt_of_le (by norm_num [P,Q,span]) T.cost
    let u := fun x => 2*x/d-1
    have hu : MapsTo u (Icc 0 d) times := by
      intro x hx
      have hx' := div_nonneg (show 0 ≤ 2*x by linarith [hx.1]) h.le
      have hy := (div_le_iff₀ h).mpr (by linarith [hx.2] : 2*x ≤ 2*d)
      unfold u;constructor <;> linarith
    have hm : MonotoneOn u (Icc 0 d) := by
      intro x _ y _ hxy
      exact sub_le_sub (div_le_div_of_nonneg_right (by linarith) h.le) le_rfl
    have hz := (account_iff.mpr hT).pull T.nonneg hu hm
    have he : (fun t => f (T.go (d * Down.clock t))) ∘ u = f ∘ T.go := by
      ext x
      simp only [Function.comp_apply,Down.clock,u]
      rw [show d*((2*x/d-1+1)/2) = x by field_simp;ring]
    rw [he] at hz
    exact ⟨⟨T.go,T.nonneg,T.start,T.stop,fun t => ⟨T.inside t,le_rfl⟩,T.speed⟩,hz⟩
  rintro ⟨T,hT⟩
  have hm : Monotone (fun x => d * Down.clock x) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (Down.clock_mono h) T.nonneg
  have hu : MapsTo (fun x => d * Down.clock x) times (Icc 0 d) := by
    intro t ht
    exact ⟨mul_nonneg T.nonneg (Down.clock_in ht).1,
      (mul_le_mul_of_nonneg_left (Down.clock_in ht).2 T.nonneg).trans_eq (mul_one d)⟩
  exact ⟨⟨T.go,T.nonneg,T.start,T.stop,fun t => (T.inside t).1,T.speed⟩,
    account_iff.mp (hT.pull (by norm_num) hu (hm.monotoneOn _))⟩

theorem floor_of_budget (hf : Admissible f) (h : Can f P Q d B) :
    crosses f (800-B) d := by
  obtain ⟨T,w,hb,hw⟩ := h
  let u : ℝ → ℝ := fun s => projIcc 0 d T.nonneg s
  have hu (s : ℝ) : u s ∈ Icc (0:ℝ) d := (projIcc 0 d T.nonneg s).property
  have hz : u 0 = 0 := by simp [u,projIcc,T.nonneg]
  have he : u d = d := by simp [u,projIcc,T.nonneg]
  refine ⟨⟨T.go ∘ u,T.nonneg,(congrArg T.go hz).trans T.start,
    (congrArg T.go he).trans T.stop,?_,?_⟩⟩
  · intro t
    refine ⟨(T.inside (u t)).1,?_⟩
    have hh := (hw 0 _ le_rfl (hu t).1 (hu t).2).2
    simp only [Function.comp_apply,T.start,P,hf.left] at hh
    simp only [Function.comp_apply]
    linarith [(hw _ _ (hu t).1 (hu t).2 le_rfl).1]
  intro s t hst
  have hh := (LipschitzWith.projIcc T.nonneg).dist_le_mul s t
  rw [Subtype.dist_eq,Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at hh
  exact (T.bound (u s) (u t)).trans (hh.trans_eq
    (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]))

theorem attained_D (hf : Admissible f) (hδ : 0 < δ) :
    fits f (D f δ) (800-bestPass f+δ) ∧
    ∀ d, fits f d (800-bestPass f+δ) → D f δ ≤ d := by
  obtain ⟨d,hd,hl⟩ := minimizer hf.smooth.continuous (possible hf
    (show 800 - bestPass f < 800 - bestPass f + δ by linarith))
  have hm : IsLeast {r | fits f r (800-bestPass f+δ)} d :=
    ⟨fits_iff.mpr hd,fun _ hr => hl _ (fits_iff.mp hr)⟩
  rw [D,hm.csInf_eq]
  exact ⟨hm.1,fun _ h => hm.2 h⟩

theorem floor_le (hf : Admissible f) (hδ : 0 < δ) : L f δ ≤ D f δ := by
  have h := floor_of_budget hf (fits_iff.mp (attained_D hf hδ).1)
  rw [show 800-(800-bestPass f+δ) = bestPass f-δ by ring] at h
  exact (attained hf hδ).2 _ h

end Descent
end Detours
