import MountainPasses.Ridge.Landmarks

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {p : Fin n → ℝ}

variable {w : ℝ → ℝ} {t : ℝ} {m : Plan w b}
variable {u : Fin (n+1) → ℝ → ℝ}
open Knot

variable {A : Set ℂ} {B : Finset (Fin (n+1))}

variable {s : Mark n → ℂ}

theorem SaddleAt.not_max {f : ℂ → ℝ} {a : ℂ} (h : SaddleAt f a t) : ¬ IsLocalMax f a := by
  obtain ⟨e,he,hf⟩ := h
  have ha := hf.self_of_nhds
  simp only [he,Complex.zero_re,Complex.zero_im,sub_self,add_zero] at ha
  intro hm
  let g := fun x : ℝ => e.symm (x:ℂ)
  have hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 a) := by
    have ht : Continuous g := e.symm.continuous.comp Complex.continuous_ofReal
    have h0 : g 0 = a := by simp [g,← he]
    simpa only [h0] using ht.continuousWithinAt (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
  obtain ⟨x,hx,h1,h2⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    (hg.eventually (hf.and (show ∀ᶠ z in 𝓝 a, f z ≤ f a from hm)))).exists
  simp [g] at h1
  nlinarith

theorem together_mapped (hb : Frame b) (hp : p ∈ chamber b) (x : ℝ) (i j : Fin (n+1)) :
    together b x i j ↔ together p (liftH b p x) i j := by
  have he (k) : liftH b p x ≤ p k ↔ x ≤ b k := by
    rw [← knot hb p k,(strict hb hp).le_iff_le]
  simp only [together,he]

namespace Assembly
variable (d : Assembly w b s u)

theorem maxima (hp : p ∈ chamber b) (z : ℂ) :
    IsLocalMax (d.land p) z ↔ ∃ i, z = s (.inl i) := by
  constructor
  · intro hz
    obtain ⟨v,rfl⟩ := (d.critical hp z).mp hz.fderiv_eq_zero
    rcases v with i|j
    · exact ⟨i,rfl⟩
    exact ((d.saddle_chart hp j).not_max hz).elim
  rintro ⟨i,rfl⟩
  exact Eventually.of_forall fun y => (d.top hp y).trans_eq (d.peak hp i).symm

theorem cuts (hp : p ∈ chamber b) (hx : 0 ≤ x) (z : ℂ) :
    d.motion.T p z ∈ MountainPasses.high (d.land p) (liftH b p x) ↔ z ∈ high d.model.F x := by
  change _ ∈ disc ∧ _ ≤ d.land p (d.motion.T p z) ↔ x ≤ d.model.F z
  rw [d.transports hp,d.motion.preserves p hp,(strict d.budget.frame hp).le_iff_le]
  exact and_iff_right_of_imp fun h => (d.model.nonnegative z).mp (hx.trans h)

theorem cuts_image (hp : p ∈ chamber b) (hx : 0 ≤ x) :
    d.motion.T p '' high d.model.F x = MountainPasses.high (d.land p) (liftH b p x) := by
  ext y
  obtain ⟨z,rfl⟩ := (d.motion.homeo hp).surjective y
  exact (d.motion.homeo hp).injective.mem_set_image.trans (d.cuts hp hx z).symm

theorem branch_image (hp : p ∈ chamber b) (hx : 0 ≤ x) (hz : z ∈ high d.model.F x) :
    d.motion.T p '' connectedComponentIn (high d.model.F x) z =
      connectedComponentIn (MountainPasses.high (d.land p) (liftH b p x)) (d.motion.T p z) := by
  rw [← d.cuts_image hp hx]
  exact (d.motion.homeo hp).image_connectedComponentIn hz

theorem branch_iff (hp : p ∈ chamber b) (hx : 0 ≤ x) (hz : z ∈ high d.model.F x) (y : ℂ) :
    d.motion.T p y ∈ connectedComponentIn (MountainPasses.high (d.land p) (liftH b p x)) (d.motion.T p z) ↔
      y ∈ connectedComponentIn (high d.model.F x) z := by
  rw [← d.branch_image hp hx hz]
  exact (d.motion.homeo hp).injective.mem_set_image

theorem read_cut (hp : p ∈ chamber b) (ht : t ∈ Icc (0:ℝ) 1) (i j : Fin (n+1)) :
    s (.inl j) ∈ connectedComponentIn (MountainPasses.high (d.land p) t) (s (.inl i)) ↔
      together p t i j := by
  obtain ⟨x,hx,rfl⟩ := covers d.budget.frame hp ht
  rw [← d.forward hp,← d.forward hp,d.branch_iff (z := mark (.inl i)) hp hx.1 (d.model.peak_high hx.2 i)]
  exact (d.model.peak_iff hx.2 i j).trans (together_mapped d.budget.frame hp x i j)

theorem contact (hp : p ∈ chamber b) (j : Fin n) :
    s (.inr j) ∈ connectedComponentIn (MountainPasses.high (d.land p) (p j)) (s (.inl j.castSucc)) ∧
    s (.inr j) ∈ connectedComponentIn (MountainPasses.high (d.land p) (p j)) (s (.inl j.succ)) := by
  have h0 : 0 ≤ b j := (Knot.self d.budget.frame).1 j |>.1.le
  have h1 : b j ≤ 1 := (Knot.self d.budget.frame).1 j |>.2.le
  rw [← knot d.budget.frame p j,← d.forward hp,← d.forward hp,← d.forward hp,
    d.branch_iff (z := mark (.inl j.castSucc)) hp h0 (d.model.peak_high h1 j.castSucc),d.branch_iff (z := mark (.inl j.succ)) hp h0 (d.model.peak_high h1 j.succ)]
  exact d.model.gap_join j

theorem paths (hp : p ∈ chamber b) (ht : t ∈ Icc (0:ℝ) 1)
    (hz : z ∈ MountainPasses.high (d.land p) t) :
    IsPathConnected (connectedComponentIn (MountainPasses.high (d.land p) t) z) ∧
    ∃ i, s (.inl i) ∈ connectedComponentIn (MountainPasses.high (d.land p) t) z := by
  obtain ⟨x,hx,rfl⟩ := covers d.budget.frame hp ht
  obtain ⟨y,rfl⟩ := (d.motion.homeo hp).surjective z
  have hy := (d.cuts hp hx.1 y).mp hz
  change IsPathConnected (connectedComponentIn _ (d.motion.T p y)) ∧
    ∃ i, s (.inl i) ∈ connectedComponentIn _ (d.motion.T p y)
  rw [← d.branch_image hp hx.1 hy]
  obtain ⟨i,hi⟩ := d.model.has_peak hx.2 hy
  exact ⟨(d.model.path_connected hx.2 hy).image (d.motion.smooth.slice hp).continuous,
    i,_,hi,d.forward hp (.inl i)⟩

end Assembly
end MountainPasses.Ridge
