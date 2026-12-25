import MountainPasses.Ridge.Model.SitesRegular

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {w : ℝ → ℝ}

variable {t : ℝ} {a : ℂ}

def high (f : ℂ → ℝ) (t : ℝ) := {z | t ≤ f z}
def clear (b : Fin n → ℝ) (t x y : ℝ) : Prop :=
  ∀ j : Fin n, gap j ∈ uIcc x y → t ≤ b j

theorem clear_lane (b : Fin n → ℝ) (t : ℝ) (hx : x ∈ ridge i) : clear b t x (peak i) := by
  intro j hj
  rcases lt_or_ge j.val i.val with hl|hl
  · have h1 := (hx j).1 hl
    have h2 := peak_right.mpr hl
    rcases mem_uIcc.mp hj with h|h <;> linarith [h.1]
  have h1 := (hx j).2 hl
  have h2 := peak_left.mpr hl
  rcases mem_uIcc.mp hj with h|h <;> linarith [h.2]

theorem clear_peak (h : t ≤ spine b x) : ∃ i : Fin (n+1), clear b t x (peak i) := by
  rcases ridge_or_gap n x with ⟨i,hi⟩|⟨j,rfl⟩
  · exact ⟨i,clear_lane b t hi⟩
  rw [spine_gap] at h
  refine ⟨j.castSucc,fun k hk => ?_⟩
  rw [uIcc_of_ge (peak_left.mpr (show j.castSucc.val ≤ j.val from le_rfl)).le] at hk
  have hu := (gap_strict n).le_iff_le.mp hk.2
  have hl : j.val ≤ k.val := by
    by_contra! ht
    exact hk.1.not_gt (peak_right.mpr ht)
  rwa [le_antisymm hu (show j ≤ k from hl)]

theorem joined_component {s : Set ℂ} (h : JoinedIn s z a) :
    a ∈ connectedComponentIn s z ∧ JoinedIn (connectedComponentIn s z) z a := by
  obtain ⟨γ,hγ⟩ := h
  have hr := (isPreconnected_range γ.continuous).subset_connectedComponentIn
    γ.source_mem_range (show range γ ⊆ s from by rintro _ ⟨t,rfl⟩; exact hγ t)
  exact ⟨hr γ.target_mem_range,γ,fun t => hr (mem_range_self t)⟩

theorem component_closed {s : Set ℂ} (h : IsClosed s) (hz : z ∈ s) :
    IsClosed (connectedComponentIn s z) := by
  apply isClosed_of_closure_subset
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hz)) (closure_minimal (connectedComponentIn_subset _ _) h)

theorem through {s : Set ℂ} {u : ℝ → ℂ} (hu : Continuous u)
    (h : ∀ p ∈ uIcc x y, u p ∈ s) : JoinedIn s (u x) (u y) := by
  have hp := ((convex_Icc (𝕜 := ℝ) (min x y) (max x y)).isPathConnected nonempty_uIcc).image hu
  exact (hp.joinedIn _ (mem_image_of_mem _ left_mem_uIcc) _
    (mem_image_of_mem _ right_mem_uIcc)).mono (by rintro _ ⟨p,hp,rfl⟩; exact h p hp)

theorem project (hb : Low b) (hz : z ∈ high (blank b) t) :
    JoinedIn (high (blank b) t) z (z.re:ℂ) := by
  let u := fun r : ℝ => (z.re:ℂ)+r • Complex.I
  have h (r) (hr : r ∈ uIcc z.im 0) : u r ∈ high (blank b) t := by
    have h1 : r^2 ≤ z.im^2 := by
      rcases mem_uIcc.mp hr with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> nlinarith
    have hu : blank b (u r) = fibre b z.re (r^2) := by simp [blank,u]
    change t ≤ blank b (u r)
    rw [hu]
    exact (show t ≤ fibre b z.re (z.im^2) from hz).trans
      ((fibre_anti hb z.re).antitoneOn (sq_nonneg r) (sq_nonneg z.im) h1)
  have he := through (u := u) (by unfold u;fun_prop) h
  rwa [show u z.im = z from vertical_at z,show u 0 = (z.re:ℂ) by simp [u]] at he

theorem blank_join (hb : Low b) (ht : t ≤ 1) (hz : z ∈ high (blank b) t)
    (ha : a ∈ high (blank b) t) (h : clear b t z.re a.re) : JoinedIn (high (blank b) t) z a := by
  have hx := (show t ≤ blank b z from hz).trans (blank_le_spine hb z)
  have hy := (show t ≤ blank b a from ha).trans (blank_le_spine hb a)
  exact (project hb hz).trans ((through Complex.continuous_ofReal
    (s := high (blank b) t) (spine_interval hb ht hx hy h)).trans (project hb ha).symm)

theorem blank_barrier (hb : Low b) {s : Set ℂ} (hc : IsPreconnected s)
    (hs : s ⊆ high (blank b) t) (hz : z ∈ s) (ha : a ∈ s) : clear b t z.re a.re := by
  intro j hj
  have h := (hc.image Complex.re Complex.continuous_re.continuousOn).ordConnected
  obtain ⟨x,hx,hj'⟩ := h.uIcc_subset (mem_image_of_mem _ hz) (mem_image_of_mem _ ha) hj
  have he := (show t ≤ blank b x from hs hx).trans (blank_le_spine hb x)
  rwa [hj',spine_gap] at he

end MountainPasses.Ridge
