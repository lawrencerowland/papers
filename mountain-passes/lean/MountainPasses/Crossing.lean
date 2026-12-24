import MountainPasses.Pass
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! A separation argument in place of the sequence of fine chains in §3.
For A the closure of the strict component at P and B the closure of the remaining
closed superlevel, the component of Q in B has to meet A. We use the finite
intersection property of its relatively clopen neighbourhoods directly. -/

noncomputable section
open Set Metric Filter Topology

namespace MountainPasses

variable {f : ℂ → ℝ} {P Q x : ℂ} {s : ℝ}

/-- A relatively clopen subset containing Q of a closed set B. -/
private def Cuts (B : Set ℂ) (Q : ℂ) :=
  {S : Set ℂ // Q ∈ S ∧ IsClosed S ∧ IsClosed (B \ S) ∧ S ⊆ B}

/-- A common point on the P-side and on the Q-side, with every intermediate
radius represented on the latter side. -/
theorem InteriorPass.crossing (h : InteriorPass f P Q s) (hf : ContinuousOn f disc)
    {A B : Set ℂ} (ha : IsCompact A) (hb : IsClosed B)
    (hp : P ∈ A) (hq : Q ∈ B) (hcover : high f s ⊆ A ∪ B) :
    ∃ x ∈ A ∩ B, ∀ r : ℝ, 0 < r → r < dist Q x → (sphere x r ∩ B).Nonempty := by
  let i₀ : Cuts B Q := ⟨B, hq, hb, by simp, Subset.rfl⟩
  letI : Nonempty (Cuts B Q) := ⟨i₀⟩
  let t : Cuts B Q → Set ℂ := fun i => i.val
  have hd : Directed (· ⊇ ·) t := by
    intro i j
    have hc : IsClosed (B \ (i.val ∩ j.val)) := by
      rw [diff_inter]
      exact i.property.2.2.1.union j.property.2.2.1
    exact ⟨⟨i.val ∩ j.val, ⟨i.property.1, j.property.1⟩,
      i.property.2.1.inter j.property.2.1, hc,
      inter_subset_left.trans i.property.2.2.2⟩, inter_subset_left, inter_subset_right⟩
  have he : (A ∩ ⋂ i, t i).Nonempty := by
    by_contra hn
    obtain ⟨i, hi⟩ := ha.elim_directed_family_closed t (fun i => i.property.2.1)
      (not_nonempty_iff_eq_empty.mp hn) hd
    have hc : high f s ⊆ (A ∪ (B \ t i)) ∪ t i := by
      intro z hz
      rcases hcover hz with ha' | hb'
      · exact Or.inl (Or.inl ha')
      by_cases ht : z ∈ t i
      · exact Or.inr ht
      exact Or.inl (Or.inr ⟨hb', ht⟩)
    obtain ⟨z, hz, hzi⟩ := h.no_closed_split hf (ha.isClosed.union i.property.2.2.1)
      i.property.2.1 (Or.inl hp) i.property.1 hc
    exact hz.elim (fun hza => (not_nonempty_iff_eq_empty.mpr hi) ⟨z,hza,hzi⟩)
      (fun hzb => hzb.2 hzi)
  obtain ⟨x,hxa,hxt⟩ := he
  have hxb : x ∈ B := mem_iInter.mp hxt i₀
  refine ⟨x, ⟨hxa,hxb⟩, ?_⟩
  intro r hr hrq
  by_contra hno
  let S := B ∩ {z | r ≤ dist z x}
  have hS : IsClosed S := hb.inter (isClosed_le continuous_const
    (continuous_id.dist continuous_const))
  have hSc : IsClosed (B \ S) := by
    have heq : B \ S = B ∩ closedBall x r := by
      ext z
      constructor
      · exact fun hz => ⟨hz.1, mem_closedBall.mpr
          (le_of_not_ge fun hge => hz.2 ⟨hz.1, hge⟩)⟩
      · rintro ⟨hz,hzr⟩
        exact ⟨hz, fun hs => hno ⟨z, mem_sphere.mpr
          (le_antisymm (mem_closedBall.mp hzr) hs.2), hz⟩⟩
    rw [heq]
    exact hb.inter isClosed_closedBall
  have hxS : x ∈ S := mem_iInter.mp hxt ⟨S, ⟨hq, hrq.le⟩, hS, hSc, inter_subset_left⟩
  exact hr.not_ge ((show r ≤ dist x x from hxS.2).trans (dist_self x).le)

def upper (f : ℂ → ℝ) (s : ℝ) (P : ℂ) := pathComponentIn (above f s) P
def other (f : ℂ → ℝ) (s : ℝ) (P : ℂ) := closure (high f s \ closure (upper f s P))

theorem upper_subset : upper f s P ⊆ above f s := pathComponentIn_subset

theorem upper_local (hf : ContinuousOn f disc)
    (hx : x ∈ closure (upper f s P)) (hpos : s < f x) :
    ∃ r > 0, ball x r ∩ disc ⊆ upper f s P := by
  have hxD : x ∈ disc := closure_minimal
    (fun z hz => (upper_subset hz).1) disc_closed hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hf x hxD).preimage_mem_nhdsWithin (Ioi_mem_nhds hpos))
  obtain ⟨z,hz,hzx⟩ := Metric.mem_closure_iff.mp hx r hr
  have hzb : z ∈ ball x r ∩ disc := ⟨mem_ball.mpr ((dist_comm z x).trans_lt hzx),
    (upper_subset hz).1⟩
  have hc := ((convex_ball x r).inter disc_convex).isPathConnected ⟨z,hzb⟩
  exact ⟨r,hr, fun y hy => JoinedIn.trans hz ((hc.joinedIn z hzb y hy).mono
    fun _ hw => ⟨hw.2, hs hw⟩)⟩

theorem other_subset (hf : ContinuousOn f disc) : other f s P ⊆ high f s :=
  closure_minimal diff_subset (high_closed hf)

theorem common_level (hf : ContinuousOn f disc)
    (ha : x ∈ closure (upper f s P)) (hb : x ∈ other f s P) : f x = s := by
  refine le_antisymm (le_of_not_gt ?_) (other_subset hf hb).2
  intro hgt
  obtain ⟨r, hr, hsub⟩ := upper_local hf ha hgt
  obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.mp hb r hr
  exact hy.2 (subset_closure (hsub ⟨mem_ball.mpr ((dist_comm y x).trans_lt hyd), hy.1.1⟩))

/-- Topological part of the circle lemma. Only continuity on the closed disc is used. -/
theorem InteriorPass.circle_contact (h : InteriorPass f P Q s) (hf : ContinuousOn f disc) :
    ∃ x ∈ inside, f x = s ∧ x ∈ closure (upper f s P) ∧ x ∈ other f s P ∧
      ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ball x R ⊆ inside ∧
        ∀ r : ℝ, 0 < r → r < R → ∃ y ∈ sphere x r, f y = s := by
  classical
  have hP : P ∈ above f s := ⟨inside_subset h.left, h.left_lt⟩
  have hp : P ∈ upper f s P := mem_pathComponentIn_self hP
  have hQ : Q ∉ closure (upper f s P) := by
    intro hq
    obtain ⟨r, hr, hs⟩ := upper_local hf hq h.right_lt
    exact h.not_joined hf (hs ⟨mem_ball_self hr, inside_subset h.right⟩)
  have hq : Q ∈ other f s P :=
    subset_closure ⟨⟨inside_subset h.right, h.right_lt.le⟩, hQ⟩
  have ha : IsCompact (closure (upper f s P)) :=
    disc_compact.of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz => (upper_subset hz).1) disc_closed)
  have hcover : high f s ⊆ closure (upper f s P) ∪ other f s P := by
    intro z hz
    by_cases hzu : z ∈ closure (upper f s P)
    · exact Or.inl hzu
    exact Or.inr (subset_closure ⟨hz,hzu⟩)
  obtain ⟨x,⟨hxa,hxb⟩,hxrad⟩ := h.crossing hf ha isClosed_closure (subset_closure hp) hq hcover
  have hxs := common_level hf hxa hxb
  have hxi : x ∈ inside := by
    have hxD := (other_subset hf hxb).1
    exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hxD)
      (fun he => h.boundary ⟨x, mem_sphere.mpr he, hxs⟩))
  have hpx : 0 < dist P x := dist_pos.mpr (fun he =>
    h.left_lt.ne (hxs.symm.trans (congrArg f he.symm)))
  have hqx : 0 < dist Q x := dist_pos.mpr (fun he =>
    h.right_lt.ne (hxs.symm.trans (congrArg f he.symm)))
  obtain ⟨ρ,hρ,hρi⟩ := Metric.mem_nhds_iff.mp (inside_open.mem_nhds hxi)
  let R := min (min 1 ρ) (min (dist P x) (dist Q x))
  have hR : 0 < R := lt_min (lt_min one_pos hρ) (lt_min hpx hqx)
  have hRsub : ball x R ⊆ inside :=
    (ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _))).trans hρi
  refine ⟨x,hxi,hxs,hxa,hxb,R,hR,le_trans (min_le_left _ _) (min_le_left _ _),hRsub,?_⟩
  intro r hr hrR
  have hrP : r < dist P x := (lt_min_iff.mp (lt_min_iff.mp hrR).2).1
  have hrQ : r < dist Q x := (lt_min_iff.mp (lt_min_iff.mp hrR).2).2
  obtain ⟨z,hzr,hzb⟩ := hxrad r hr hrQ
  obtain ⟨y,hyu,hyx⟩ := Metric.mem_closure_iff.mp hxa r hr
  have hconn : IsPreconnected (upper f s P) :=
    (isPathConnected_pathComponentIn hP).isConnected.2
  obtain ⟨w,hwu,hwr⟩ := hconn.intermediate_value hyu hp
    (f := fun v => dist v x) (continuous_id.dist continuous_const).continuousOn
    (show r ∈ Icc (dist y x) (dist P x) from ⟨(dist_comm y x).trans_le hyx.le,hrP.le⟩)
  have hw : w ∈ sphere x r := mem_sphere.mpr hwr
  have hd : sphere x r ⊆ disc := (sphere_subset_ball hrR).trans (hRsub.trans inside_subset)
  have hc : IsPathConnected (sphere x r) :=
    isPathConnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) x hr.le
  by_contra hn
  have hs : sphere x r ⊆ above f s := by
    intro v hv
    refine ⟨hd hv, lt_of_not_ge ?_⟩
    intro hle
    exact hn (hc.isConnected.2.intermediate_value hv hw (hf.mono hd)
      ⟨hle,(upper_subset hwu).2.le⟩)
  have hzu : z ∈ upper f s P := JoinedIn.trans hwu ((hc.joinedIn w hw z hzr).mono hs)
  exact hn ⟨z,hzr,common_level hf (subset_closure hzu) hzb⟩

end MountainPasses
