import Water.Bridge

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.FixedFloor
open Paired Paired.Sard

open Last
open Down

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! At any point strictly above the water, a sufficiently small loss
of height cannot bring us below water. On an interval at the waterline
we can walk for free in either direction. Together these observations
extend the ascent principle all the way down to the waterline. -/

variable {K Ω : Set ℂ} {g : ℂ → ℝ} {P Q U V : ℂ}

theorem safe (T : Trail Ω g U V d) (h : a ≤ g U - d) :
    Nonempty (Trail (core Ω g a) g U V d) := by
  refine ⟨{T with stays := ?_}⟩
  intro s hs
  have h₁ := (T.control _ begin_mem _ hs hs.1).2.2
  have h₂ := (T.control _ hs _ end_mem hs.2).2.1
  rw [T.start,T.first] at h₁
  rw [T.last] at h₂
  exact ⟨T.stays _ hs,by linarith⟩

theorem above (H : Region Ω g) (hu : U ∈ Ω) (hv : V ∈ Ω)
    (h : a < g U) (he : toPeak Ω g V U = 0) : toPeak (core Ω g a) g V U = 0 := by
  apply le_antisymm _ (toPeak_nonneg ..)
  by_contra! hp
  have ht := lt_min hp (sub_pos.mpr h)
  obtain ⟨d,hd,⟨T⟩⟩ := H.nearly hu hv (he.trans_lt ht)
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hd
  exact hl.not_ge (toPeak_le (safe T (by linarith : a ≤ g U-d)).some)

theorem above_either (H : Region Ω g) (hp : P ∈ Ω) (hq : Q ∈ Ω)
    (hu : U ∈ Ω) (h : a < g U) (he : effort Ω g P Q U = 0) :
    effort (core Ω g a) g P Q U = 0 := by
  unfold effort at he
  apply le_antisymm _ (effort_nonneg ..)
  rcases min_choice (toPeak Ω g P U) (toPeak Ω g Q U) with h' | h'
  · exact (min_le_left ..).trans_eq (above H hu hp h (h'.symm.trans he))
  exact (min_le_right ..).trans_eq (above H hu hq h (h'.symm.trans he))

namespace Bridge

variable (D : Bridge K g P Q)

theorem at_first : D.path (-1) ∈ K := D.stays first_time
theorem at_last : D.path 1 ∈ K := D.stays last_time

theorem on_flat (hx : x ∈ times) (hy : y ∈ times)
    (h : ∀ t ∈ uIcc x y, g (D.path t) = a) :
    effort K g P Q (D.path x) ≤ effort K g P Q (D.path y) := by
  have T := (D.flat hx hy h).some
  have hp := prepend T (D.reaches hy (Or.inl rfl))
  have hq := prepend T (D.reaches hy (Or.inr rfl))
  rw [zero_add] at hp hq
  exact min_le_min hp hq

theorem extend (stay : ∀ t ∈ times, a ≤ g (D.path t))
    (higher : ∀ t ∈ times, a < g (D.path t) → effort K g P Q (D.path t) = 0)
    (hx : x ∈ times) : effort K g P Q (D.path x) = 0 := by
  let e := effort K g P Q ∘ D.path
  have hc : ContinuousOn e times :=
    fun t ht => (D.cont (Or.inl rfl) t ht).min (D.cont (Or.inr rfl) t ht)
  have hp : P ∈ K := D.first ▸ D.at_first
  have hq : Q ∈ K := D.last ▸ D.at_last
  have hl : e (-1) = 0 := by
    simp only [e,Function.comp_apply,D.first]
    exact (effort_at g hp hq).1
  have hk : IsCompact {t ∈ Icc (-1) x | e t = 0} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_eq (hc.mono (Icc_subset_Icc_right hx.2)) continuousOn_const)
      fun _ ht => ht.1
  obtain ⟨z,hz⟩ := hk.exists_isGreatest ⟨-1,⟨le_rfl,hx.1⟩,hl⟩
  have hzt : z ∈ times := Icc_subset_Icc_right hx.2 hz.1.1
  rcases hz.1.1.2.eq_or_lt with rfl | ht
  · exact hz.1.2
  have hi : Ioc z x ⊆ {t ∈ times | (g ∘ D.path) t = a} := by
    intro t h
    have ht' : t ∈ times := ⟨hzt.1.trans h.1.le,h.2.trans hx.2⟩
    refine ⟨ht',le_antisymm (le_of_not_gt ?_) (stay t ht')⟩
    intro hs
    exact h.1.not_ge (hz.2 ⟨⟨ht'.1,h.2⟩,higher t ht' hs⟩)
  have hi' := closure_minimal hi (isClosed_Icc.isClosed_eq D.change.continuousOn
    continuousOn_const)
  rw [closure_Ioc ht.ne] at hi'
  have hs : ∀ t ∈ uIcc x z, g (D.path t) = a := by
    rw [uIcc_comm,uIcc_of_le ht.le]
    exact fun _ h => (hi' h).2
  exact ((D.on_flat hx hzt hs).trans_eq hz.1.2).antisymm (effort_nonneg ..)

end Bridge

/-- A tie between the two ascent costs occurs on the given bridge.
The resulting nearly optimal crossing can leave the bridge, but it
never leaves the prescribed dry ground. -/
theorem escape_dry (H : Region Ω g) (D : Bridge (core Ω g a) g P Q)
    (free : ∀ w ∈ Ω, a < g w → effort Ω g P Q w = 0)
    (he : g P - a < d) :
    ∃ b < d, Nonempty (Trail (core Ω g a) g P Q b) := by
  let K := core Ω g a
  have hp : P ∈ K := D.first ▸ D.at_first
  have hq : Q ∈ K := D.last ▸ D.at_last
  let h := fun t => toPeak K g P (D.path t) - toPeak K g Q (D.path t)
  have hc : ContinuousOn h times := (D.cont (Or.inl rfl)).sub (D.cont (Or.inr rfl))
  have h0 : (0:ℝ) ∈ Icc (h (-1)) (h 1) := by
    unfold h;rw [D.first,D.last,toPeak_self g hp,toPeak_self g hq]
    exact ⟨sub_nonpos.mpr (toPeak_nonneg ..),sub_nonneg.mpr (toPeak_nonneg ..)⟩
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc first_time.2 hc h0
  have hu : effort K g P Q (D.path t) = 0 :=
    D.extend (a := a) (fun _ h => (D.stays h).2)
      (fun _ h ha => above_either H hp.1 hq.1 (D.stays h).1 ha
        (free _ (D.stays h).1 ha)) ht
  have h' : toPeak K g P (D.path t) = toPeak K g Q (D.path t) := sub_eq_zero.mp heq
  rw [effort,h',min_self] at hu
  let ε := (d-(g P-a))/2
  have hε : 0 < ε := div_pos (sub_pos.mpr he) (by norm_num)
  obtain ⟨b,⟨T⟩,hb⟩ := exists_lt_of_csInf_lt (D.reaches ht (Or.inl rfl))
    ((h'.trans hu).trans_lt hε)
  obtain ⟨c,⟨U⟩,hc'⟩ := exists_lt_of_csInf_lt (D.reaches ht (Or.inr rfl))
    (hu.trans_lt hε)
  refine ⟨_,?_,⟨T.reverse.join U⟩⟩
  unfold ε at *
  linarith [(D.stays ht).2]

end Water.FixedFloor
