import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! The closed disc, literal path minima, and separation at the supremal height.
Functions on the disc are represented by ambient functions. Only values on the disc enter here. -/

noncomputable section
open Set Metric Filter Topology

namespace MountainPasses

def disc : Set ℂ := closedBall 0 1
def inside : Set ℂ := ball 0 1

theorem inside_subset : inside ⊆ disc := ball_subset_closedBall
theorem disc_closed : IsClosed disc := isClosed_closedBall
theorem disc_compact : IsCompact disc := isCompact_closedBall _ _
theorem disc_convex : Convex ℝ disc := convex_closedBall _ _
theorem inside_open : IsOpen inside := isOpen_ball

def high (f : ℂ → ℝ) (s : ℝ) := {x ∈ disc | s ≤ f x}
def above (f : ℂ → ℝ) (s : ℝ) := {x ∈ disc | s < f x}

def minima (f : ℂ → ℝ) (P Q : ℂ) : Set ℝ :=
  {m | ∃ γ : Path P Q, range γ ⊆ disc ∧ IsLeast (f '' range γ) m}

def passHeight (f : ℂ → ℝ) (P Q : ℂ) := sSup (minima f P Q)

structure InteriorPass (f : ℂ → ℝ) (P Q : ℂ) (s : ℝ) : Prop where
  left : P ∈ inside
  right : Q ∈ inside
  distinct : P ≠ Q
  height : s = passHeight f P Q
  left_lt : s < f P
  right_lt : s < f Q
  boundary : s ∉ f '' sphere 0 1

variable {f g : ℂ → ℝ} {P Q : ℂ} {s : ℝ}

theorem high_closed (hf : ContinuousOn f disc) : IsClosed (high f s) :=
  disc_closed.isClosed_le continuousOn_const hf

theorem minima_bdd (f : ℂ → ℝ) (P Q : ℂ) : BddAbove (minima f P Q) := by
  refine ⟨f P, ?_⟩
  rintro m ⟨γ, _, hm⟩
  exact hm.2 (mem_image_of_mem f (show P ∈ range γ from ⟨0, γ.source⟩))

theorem minima_nonempty (hf : ContinuousOn f disc) (hp : P ∈ disc) (hq : Q ∈ disc) :
    (minima f P Q).Nonempty := by
  obtain ⟨γ, hγ⟩ := (disc_convex.isPathConnected ⟨P, hp⟩).joinedIn P hp Q hq
  have hsub : range γ ⊆ disc := range_subset_iff.mpr hγ
  obtain ⟨m, hm⟩ := ((isCompact_range γ.continuous).image_of_continuousOn
    (hf.mono hsub)).exists_isLeast ((range_nonempty γ).image f)
  exact ⟨m, γ, hsub, hm⟩

theorem InteriorPass.not_joined (h : InteriorPass f P Q s) (hf : ContinuousOn f disc) :
    ¬ JoinedIn (above f s) P Q := by
  rintro ⟨γ, hγ⟩
  have hsub : range γ ⊆ disc := range_subset_iff.mpr fun t => (hγ t).1
  obtain ⟨m, hm⟩ := ((isCompact_range γ.continuous).image_of_continuousOn
    (hf.mono hsub)).exists_isLeast ((range_nonempty γ).image f)
  have hm' : m ≤ s := h.height.symm ▸
    (show m ≤ passHeight f P Q from le_csSup (minima_bdd f P Q) ⟨γ, hsub, hm⟩)
  obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := hm.1
  exact (hγ t).2.not_ge hm'

/-- Two disjoint closed sets covering the closed superlevel at a pass cannot separate the
endpoints. A compact gap would bound *every* path minimum strictly below the supremum. -/
theorem InteriorPass.no_closed_split (h : InteriorPass f P Q s) (hf : ContinuousOn f disc)
    {A B : Set ℂ} (ha : IsClosed A) (hb : IsClosed B) (hp : P ∈ A) (hq : Q ∈ B)
    (hcover : high f s ⊆ A ∪ B) : (A ∩ B).Nonempty := by
  by_contra hn
  obtain ⟨u,v,hu,hv,hau,hbv,hdis⟩ := normal_separation ha hb
    (not_not.mp (mt not_disjoint_iff_nonempty_inter.mp hn))
  have hc : IsCompact (disc ∩ (u ∪ v)ᶜ) :=
    disc_compact.inter_right (hu.union hv).isClosed_compl
  obtain ⟨a, ha', hgap⟩ := hc.exists_forall_le' (hf.neg.mono inter_subset_left)
    (a := -s) (by
      intro x hx
      exact neg_lt_neg (lt_of_not_ge fun hle =>
        hx.2 ((union_subset_union hau hbv) (hcover ⟨hx.1, hle⟩))))
  have hub : passHeight f P Q ≤ -a := by
    apply csSup_le (minima_nonempty hf (inside_subset h.left) (inside_subset h.right))
    rintro m ⟨γ, hγ, hm⟩
    have hnot : ¬ range γ ⊆ u ∪ v := by
      intro hs
      obtain ⟨x, _, hx, hy⟩ := isPreconnected_range γ.continuous u v hu hv hs
        ⟨P, ⟨0, γ.source⟩, hau hp⟩ ⟨Q, ⟨1, γ.target⟩, hbv hq⟩
      exact disjoint_left.mp hdis hx hy
    obtain ⟨x,hx,hnx⟩ := not_subset.mp hnot
    exact (hm.2 (mem_image_of_mem f hx)).trans (by linarith [hgap x ⟨hγ hx, hnx⟩])
  linarith [h.height]

/-- Uniform stability, first in its one-sided form. -/
theorem passHeight_le_add (hf : ContinuousOn f disc) (hg : ContinuousOn g disc)
    (hp : P ∈ disc) (hq : Q ∈ disc) {c : ℝ} (h : ∀ z ∈ disc, f z ≤ g z + c) :
    passHeight f P Q ≤ passHeight g P Q + c := by
  apply csSup_le (minima_nonempty hf hp hq)
  rintro m ⟨γ, hγ, hm⟩
  obtain ⟨n, hn⟩ := ((isCompact_range γ.continuous).image_of_continuousOn
    (hg.mono hγ)).exists_isLeast ((range_nonempty γ).image g)
  have hn' : n ≤ passHeight g P Q := le_csSup (minima_bdd g P Q) ⟨γ, hγ, hn⟩
  obtain ⟨x,hx,rfl⟩ := hn.1
  exact (hm.2 (mem_image_of_mem f hx)).trans ((h x (hγ hx)).trans (add_le_add_right hn' _))

theorem passHeight_stable (hf : ContinuousOn f disc) (hg : ContinuousOn g disc)
    (hp : P ∈ disc) (hq : Q ∈ disc) {c : ℝ} (h : ∀ z ∈ disc, |f z - g z| ≤ c) :
    |passHeight f P Q - passHeight g P Q| ≤ c := by
  have h₁ := passHeight_le_add hf hg hp hq (c := c)
    (fun z hz => by linarith [(abs_le.mp (h z hz)).2])
  have h₂ := passHeight_le_add hg hf hp hq (c := c)
    (fun z hz => by linarith [(abs_le.mp (h z hz)).1])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end MountainPasses
