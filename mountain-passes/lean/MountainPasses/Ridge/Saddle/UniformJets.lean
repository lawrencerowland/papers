import MountainPasses.Ridge.Saddle.Jet

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {ι : Type}

/-- Uniform two-jet bounds in charts centred at zero. No regularity in the
index is required. -/
def BoundedJets (u : ι → E → F) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ i, Jet (u i) 0 C

namespace BoundedJets
variable {u k : ι → E → F} {g : ι → F → G}

theorem point (h : BoundedJets u) (i : ι) : ContDiffAt ℝ ∞ (u i) 0 := by
  obtain ⟨_,_,hu⟩ := h
  exact (hu i).smooth

theorem join {P : ι → Prop}
    (h : BoundedJets fun i : {i // P i} => u i.val)
    (k : BoundedJets fun i : {i // ¬P i} => u i.val) : BoundedJets u := by
  obtain ⟨C,hC,hu⟩ := h
  obtain ⟨L,hL,hk⟩ := k
  refine ⟨max C L,hC.trans (le_max_left _ _),fun i => ?_⟩
  by_cases hi : P i
  · exact (hu ⟨i,hi⟩).mono (le_max_left _ _)
  exact (hk ⟨i,hi⟩).mono (le_max_right _ _)

theorem reindex {κ : Type} (h : BoundedJets u) (a : κ → ι) :
    BoundedJets (fun i => u (a i)) := by
  obtain ⟨C,hC,hu⟩ := h
  exact ⟨C,hC,fun i => hu (a i)⟩

theorem congr (hu : BoundedJets u) (he : ∀ i, k i =ᶠ[𝓝 0] u i) : BoundedJets k := by
  obtain ⟨C,hC,h⟩ := hu
  exact ⟨C,hC,fun i => (h i).congr (he i)⟩

theorem const {a : ι → F} {C : ℝ} (ha : ∀ i, ‖a i‖ ≤ C) :
    BoundedJets (fun i (_ : E) => a i) := by
  have hp : 0 ≤ max 1 C := le_trans zero_le_one (le_max_left _ _)
  refine ⟨max 1 C,le_max_left _ _,fun i =>
    ⟨contDiffAt_const,(ha i).trans (le_max_right _ _),?_,?_⟩⟩
  · intro v
    simp only [fderiv_fun_const, Pi.zero_apply,ContinuousLinearMap.zero_apply,norm_zero]
    positivity
  intro v w
  change ‖fderiv ℝ (fderiv ℝ (Function.const E (a i))) 0 v w‖ ≤ _
  rw [fderiv_const]
  change ‖fderiv ℝ (Function.const E (0 : E →L[ℝ] F)) 0 v w‖ ≤ _
  rw [fderiv_const]
  simp only [Pi.zero_apply,ContinuousLinearMap.zero_apply,norm_zero]
  positivity

theorem number (a : F) : BoundedJets (fun (_ : ι) (_ : E) => a) :=
  const (C := ‖a‖) fun _ => le_rfl

theorem fixed {f : E → F} (hf : ContDiffAt ℝ ∞ f 0) :
    BoundedJets (fun (_ : ι) => f) := by
  obtain ⟨C,hC,h⟩ := Jet.compact (isCompact_singleton (x := (0 : E))) (u := f)
    (fun _ hx => (mem_singleton_iff.mp hx).symm ▸ hf)
  exact ⟨C,hC,fun _ => h 0 rfl⟩

theorem var : BoundedJets (fun (_ : ι) (x : E) => x) := fixed contDiffAt_id

theorem prodMk {v : ι → E → G} (hu : BoundedJets u) (hv : BoundedJets v) :
    BoundedJets (fun i x => (u i x,v i x)) := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨L,hL,l⟩ := hv
  exact ⟨max C L,hC.trans (le_max_left _ _),fun i =>
    ((h i).mono (le_max_left C L)).prodMk ((l i).mono (le_max_right C L))⟩

theorem compose (hu : BoundedJets u) {L : ℝ} (hL : 1 ≤ L)
    (hg : ∀ i, Jet (g i) (u i 0) L) :
    BoundedJets (fun i x => g i (u i x)) := by
  obtain ⟨C,hC,h⟩ := hu
  exact ⟨L*(1+C+C^2),one_le_mul_of_one_le_of_one_le hL (by nlinarith),fun i => (hg i).comp (h i)⟩

theorem onCompact (hu : BoundedJets u) {s : Set F} (hs : IsCompact s)
    {f : F → G} (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) (h : ∀ i, u i 0 ∈ s) :
    BoundedJets (fun i x => f (u i x)) := by
  obtain ⟨L,hL,hl⟩ := Jet.compact hs hf
  exact hu.compose (g := fun _ => f) hL fun i => hl _ (h i)

theorem atValue (hu : BoundedJets u) {y : F} {f : F → G} (hf : ContDiffAt ℝ ∞ f y)
    (h : ∀ i, u i 0 = y) : BoundedJets (fun i x => f (u i x)) :=
  hu.onCompact (isCompact_singleton (x := y))
    (fun _ hx => (mem_singleton_iff.mp hx).symm ▸ hf) h

theorem apply [ProperSpace F] (hu : BoundedJets u) {f : F → G} (hf : ContDiff ℝ ∞ f) :
    BoundedJets (fun i x => f (u i x)) := by
  obtain ⟨C,_,h⟩ := hu
  exact BoundedJets.onCompact (u := u) ⟨max 1 C,le_max_left _ _,
      fun i => (h i).mono (le_max_right _ _)⟩
    (isCompact_closedBall (0:F) C) (fun _ _ => hf.contDiffAt)
    fun i => by rw [mem_closedBall,dist_zero_right]; exact (h i).val

theorem add [ProperSpace F] (hu : BoundedJets u) (hk : BoundedJets k) :
    BoundedJets (fun i x => u i x + k i x) :=
  (hu.prodMk hk).apply (f := fun z => z.1 + z.2) (by fun_prop)

theorem sub [ProperSpace F] (hu : BoundedJets u) (hk : BoundedJets k) :
    BoundedJets (fun i x => u i x - k i x) :=
  (hu.prodMk hk).apply (f := fun z => z.1 - z.2) (by fun_prop)

theorem smul [ProperSpace F] {a : ι → E → ℝ} (ha : BoundedJets a) (hu : BoundedJets u) :
    BoundedJets (fun i x => a i x • u i x) :=
  (ha.prodMk hu).apply (f := fun z => z.1 • z.2) (by fun_prop)

variable {a b : ι → E → ℝ}

theorem mul (ha : BoundedJets a) (hb : BoundedJets b) :
    BoundedJets (fun i x => a i x * b i x) := ha.smul hb

theorem pow (ha : BoundedJets a) (n : ℕ) :
    BoundedJets (fun i x => (a i x)^n) :=
  ha.apply (f := fun z => z^n) (by fun_prop)

theorem inv (ha : BoundedJets a) (h : ∀ i, a i 0 = 1) :
    BoundedJets (fun i x => (a i x)⁻¹) :=
  ha.atValue (f := fun z => z⁻¹) (by fun_prop (disch := norm_num)) h

theorem div (ha : BoundedJets a) (hb : BoundedJets b) (h : ∀ i, b i 0 = 1) :
    BoundedJets (fun i x => a i x / b i x) := by
  simp only [div_eq_mul_inv]
  exact ha.mul (hb.inv h)

end BoundedJets
end MountainPasses.Ridge
