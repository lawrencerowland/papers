import Detours.Extend

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

/-- A single comparison, at a clearance smaller than 1/(i+1). -/
def longer_at (i : ℕ) (f g : Plane → ℝ) :=
  ∃ δ ∈ Ioo (0:ℝ) (1/((i:ℝ)+1)), (i:ℝ)*(1+|L g δ|) < L f δ

/-- Fix enough initial strips that later changes cannot affect this comparison. -/
def saved (k i : ℕ) (N M : Plan) :=
  ∀ N' M' : Plan, Good N' → Good M' → Agree k N N' → Agree k M M' →
    longer_at i (mountain N') (mountain M')

variable {N M J : Plan} {k i b : ℕ}

theorem saved.mono (h : saved k i N M) (hk : k ≤ b) (hn : Agree k N J) :
    saved b i J M :=
  fun A B ha hb hA hB => h A B ha hb (hn.trans (hA.mono hk)) (hB.mono hk)

theorem outpace (hn : Good N) (hm : Good M) (k i : ℕ) :
    ∃ (J : Plan) (b : ℕ), Good J ∧ Extend k i N J ∧ k < b ∧ saved b i J M := by
  have hh : Subpower (L (mountain M)) := subpower hm.fixed.1
  obtain ⟨J,hj,he,hf⟩ := faster_extension hn hh k i
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo 0 (1/((i:ℝ)+1)) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨δ,hd,hg⟩ := (hp.and (hf i)).exists
  obtain ⟨m,hl⟩ := local_prefix hd.1
  refine ⟨J,max (k+1) m,hj,he,by omega,?_⟩
  intro A B ha hb hA hB
  have h₁ := (hl (hA.mono (le_max_right _ _))).length
    hj.fixed.2.2.1 ha.fixed.2.2.1 hd.1 le_rfl
  have h₂ := (hl (hB.mono (le_max_right _ _))).length
    hm.fixed.2.2.1 hb.fixed.2.2.1 hd.1 le_rfl
  exact ⟨δ,hd,by rw [← h₁,← h₂];exact hg⟩

structure Pair where
  a : Plan
  b : Plan
  ha : Good a
  hb : Good b
  stop : ℕ

def round (i : ℕ) (P Q : Pair) :=
  P.stop < Q.stop ∧ Extend P.stop i P.a Q.a ∧ Extend P.stop i P.b Q.b ∧
    saved Q.stop i Q.a Q.b ∧ saved Q.stop i Q.b Q.a

theorem play (i : ℕ) (P : Pair) : ∃ Q, round i P Q := by
  obtain ⟨A,j,ha,h₁,hj,hA⟩ := outpace P.ha P.hb P.stop i
  obtain ⟨B,k,hb,h₂,hk,hB⟩ := outpace P.hb ha j i
  refine ⟨⟨A,B,ha,hb,k⟩,hj.trans hk,h₁,h₂.mono hj.le le_rfl,?_,hB⟩
  exact fun U V hu hv hu' hv' => hA U V hu hv (hu'.mono hk.le)
    (h₂.same.trans (hv'.mono hk.le))

theorem follow (P : Pair) : ∃ F : ℕ → Pair, F 0 = P ∧ ∀ n, round n (F n) (F (n+1)) := by
  choose f hf using play
  let F : ℕ → Pair := Nat.rec P f
  exact ⟨F,rfl,fun n => hf n (F n)⟩

/-- Diagonal passage. A given strip stops changing. A given derivative
order has a uniform bound at every sufficiently late alteration. -/
theorem settle (F : ℕ → Plan) (K : ℕ → ℕ) (hk : StrictMono K)
    (hg : ∀ i, Good (F i)) (hs : ∀ i, Extend (K i) i (F i) (F (i+1))) :
    ∃ J, Good J ∧ ∀ i, Extend (K i) i (F i) J := by
  have he (i j : ℕ) (h : i ≤ j) : Extend (K i) i (F i) (F j) := by
    induction j, h using Nat.le_induction with
    | base => exact Extend.refl _ _ _
    | succ j hj ih => exact ih.trans ((hs j).mono (hk.monotone hj) hj)
  let J : Plan := fun n => F (n+1) n
  have hJ (i : ℕ) : Extend (K i) i (F i) J := by
    have hl (n : ℕ) : J n = F (max i (n+1)) n :=
      (he (n+1) _ (le_max_right i _)).same n ((Nat.lt_succ_self n).trans_le (hk.id_le _))
    refine ⟨?_,?_,?_⟩
    · intro n hn
      rw [hl n]
      exact (he i _ (le_max_left _ _)).same n hn
    · intro n
      rw [hl n]
      exact (he i _ (le_max_left _ _)).more n
    intro n hn j hj
    rw [hl n] at hn
    have hh := (he i _ (le_max_left _ _)).guard n hn j hj
    unfold frequency
    rw [hl n]
    exact hh
  refine ⟨J,⟨fun n => (hg (n+1)).many n,?_⟩,hJ⟩
  intro j
  filter_upwards [(hg j).slow j] with n hn
  by_cases h : F j n = J n
  · simpa only [frequency,h] using hn
  exact (hJ j).guard n h j le_rfl

end Waves
end Detours
