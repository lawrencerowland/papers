import Water.Mesh

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

namespace Probe

/-! Deterministic questions. A node queries one real level and can
branch on the full exact real answer. The output is a lower bracket end. -/

inductive Plan : ℕ → Type
| done (z : ℝ) : Plan 0
| ask {n : ℕ} (t : ℝ) (next : ℝ → Plan n) : Plan (n+1)

def Plan.run : {n : ℕ} → Plan n → (ℝ → ℝ) → ℝ
| _, .done z, _ => z
| _, .ask t next, F => (next (F t)).run F

/-- The same readings at each visited node, not only the same output. -/
def Plan.agree : {n : ℕ} → Plan n → (ℝ → ℝ) → (ℝ → ℝ) → Prop
| _, .done _, _, _ => True
| _, .ask t next, F, G => F t = G t ∧ (next (F t)).agree F G

theorem Plan.agree_run {n : ℕ} (p : Plan n) {F G : ℝ → ℝ} (h : p.agree F G) :
    p.run F = p.run G := by
  induction p with
  | done => rfl
  | ask t next ih =>
    rw [Plan.agree] at h
    rw [Plan.run,Plan.run,← h.1]
    exact ih (F t) h.2

def Resolves {X : Type*} (S : Set X) (F : X → ℝ → ℝ) (s : X → ℝ) (w : ℝ) (n : ℕ) : Prop :=
  ∃ p : Plan n, ∀ x ∈ S, s x ∈ Icc (p.run (F x)) (p.run (F x) + w)

variable {X : Type*} {S : Set X} {F : X → ℝ → ℝ} {s : X → ℝ} {w : ℝ} {n : ℕ}

theorem prepend (t : ℝ)
    (h : ∀ y : ℝ, Resolves {x ∈ S | F x t = y} F s w n) :
    Resolves S F s w (n+1) := by
  classical
  unfold Resolves at *
  choose next hnext using h
  exact ⟨Plan.ask t next,fun x hx => hnext (F x t) x ⟨hx,rfl⟩⟩

theorem batch (L : List ℝ)
    (h : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, ∀ t ∈ L, F x t = F y t) → Resolves T F s w n) :
    Resolves S F s w (n+L.length) := by
  induction L generalizing S with
  | nil => exact h S Subset.rfl (by simp)
  | cons t L ih =>
    rw [List.length_cons,← Nat.add_assoc]
    apply prepend t
    intro r
    apply ih
    intro T hT hsame
    apply h T (fun x hx => (hT hx).1)
    intro x hx y hy u hu
    rcases List.mem_cons.mp hu with hu|hu
    · rw [hu,(hT hx).2,(hT hy).2]
    exact hsame x hx y hy u hu

theorem bracket (s : X → ℝ) (S : Set X) (h : ∀ x ∈ S, ∀ y ∈ S, |s x-s y| ≤ w) :
    ∃ z : ℝ, ∀ x ∈ S, s x ∈ Icc z (z+w) := by
  rcases S.eq_empty_or_nonempty with he | ⟨u,hu⟩
  · exact ⟨0,by simp [he]⟩
  have lb (x : X) (hx : x ∈ S) : s x-w ∈ lowerBounds (s '' S) := by
    rintro _ ⟨y,hy,rfl⟩
    linarith [(abs_le.mp (h x hx y hy)).2]
  refine ⟨sInf (s '' S),?_⟩
  intro x hx
  exact ⟨csInf_le ⟨_,lb u hu⟩ (mem_image_of_mem s hx),
    by linarith [le_csInf ⟨_,mem_image_of_mem s hu⟩ (lb x hx)]⟩

def questions (z h : ℝ) := [z-2*h-h,z-2*h,z-2*h+h,z+3*h-h,z+3*h,z+3*h+h]

theorem mem_questions (z h t : ℝ) : t ∈ questions z h ↔ t ∈ six z h := by
  simp [questions,six,triple]
  tauto

variable {σ : ℝ → ℝ} {a : X → ℝ} {a₀ K H h z : ℝ}

/-- Abstracting over the input type lets the data be actual hills
or just an admissible set of height distributions. -/
def Models (S : Set X) (F : X → ℝ → ℝ) (s a : X → ℝ) (σ : ℝ → ℝ) (a₀ K H : ℝ) :=
  ∀ x ∈ S, a₀ ≤ a x ∧ Profile σ (F x) (s x) (a x) K H

theorem one_round (hm : Models S F s a σ a₀ K H)
    (hp : 0 < a₀) (hh : 0 < h) (hH : h ≤ H) (hb : ∀ x ∈ S, s x ∈ Icc z (z+h))
    (he : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ questions z h, F x t = F y t) :
    ∃ b : ℝ, ∀ x ∈ S, s x ∈ Icc b (b + 32*K*h*σ (Real.sqrt h)/a₀) := by
  apply bracket
  intro x hx y hy
  rw [le_div_iff₀ hp,mul_comm]
  have hread : ∀ t ∈ six z h, |F x t - F y t| ≤ 0 := by
    intro t ht
    rw [he x hx y hy t ((mem_questions z h t).mpr ht),sub_self,abs_zero]
  have hu := six_readings (hm x hx).2 (hm y hy).2 hp (hm x hx).1 (hm y hy).1
    hh hH (hb x hx) (hb y hy) hread
  simpa only [mul_zero,zero_add] using hu

theorem adaptive_from (hm : Models S F s a σ a₀ K H)
    (hp : 0 < a₀) (u : ℕ → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ H)
    (hstep : ∀ i, 32*K*(u i)*σ (Real.sqrt (u i))/a₀ ≤ u (i+1))
    (k : ℕ) (hb : ∀ x ∈ S, s x ∈ Icc z (z+u k)) (n : ℕ) :
    Resolves S F s (u (k+n)) (6*n) := by
  induction n generalizing S k z with
  | zero => exact ⟨Plan.done z,hb⟩
  | succ n ih =>
    rw [Nat.mul_succ,show (6:ℕ) = (questions z (u k)).length from rfl]
    apply batch
    intro T hT hsame
    have ht : Models T F s a σ a₀ K H := fun x hx => hm x (hT hx)
    obtain ⟨b,hb'⟩ := one_round ht hp (hu k).1 (hu k).2 (fun x hx => hb x (hT hx)) hsame
    have hnext : ∀ x ∈ T, s x ∈ Icc b (b+u (k+1)) :=
      fun x hx => ⟨(hb' x hx).1,(hb' x hx).2.trans (add_le_add_left (hstep k) _)⟩
    rw [show k+n.succ = k+1+n by omega]
    exact ih ht (k+1) hnext

theorem adaptive (hm : Models S F s a σ a₀ K H)
    (hp : 0 < a₀) (u : ℕ → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ H)
    (hstep : ∀ i, 32*K*(u i)*σ (Real.sqrt (u i))/a₀ ≤ u (i+1))
    (hb : ∀ x ∈ S, s x ∈ Icc z (z+u 0)) (n : ℕ) :
    Resolves S F s (u n) (6*n) := by
  simpa only [zero_add] using adaptive_from hm hp u hu hstep 0 hb n

end Probe
end Water
