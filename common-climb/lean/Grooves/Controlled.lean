import Grooves.TiltRate
import Grooves.Shrinking
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

open Route

/-- The amplitude can absorb an arbitrarily large slope of the angular factor. -/
theorem depth_choice {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (n : ℕ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/2 ∧ 2*a ≤ gap n ∧ a*(L+K) ≤ 1 := by
  let a := min (min (1/2) (gap n/2)) (1/(1+L+K))
  have ha : 0 < a := lt_min (lt_min (by norm_num) (half_pos (gap_pos n))) (by positivity)
  have hx : a ≤ min (1/2) (gap n/2) := min_le_left _ _
  have hz : a ≤ 1/(1+L+K) := min_le_right _ _
  exact ⟨a,ha,hx.trans (min_le_left _ _),by linarith [hx.trans (min_le_right _ _)],
    by linarith [(le_div_iff₀ (by positivity : 0 < 1+L+K)).mp hz]⟩

theorem turn_count {a M : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hM : 0 ≤ M) :
    ∃ k : ℕ, 0 < k ∧ M+1 ≤ 2*(k:ℝ)*a ∧ 2*(k:ℝ)*a ≤ M+2 := by
  let x := (M+1)/(2*a)
  have hx : 0 < x := by unfold x;positivity
  have ht : M+1 ≤ (⌈x⌉₊:ℝ)*(2*a) :=
    (div_le_iff₀ (by positivity : 0 < 2*a)).mp (Nat.le_ceil x)
  have hu : ((⌈x⌉₊:ℝ)-1)*(2*a) < M+1 := by
    rw [← lt_div_iff₀ (by positivity : 0 < 2*a)]
    exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hx.le)
  exact ⟨⌈x⌉₊,Nat.ceil_pos.mpr hx,by linarith,by linarith⟩

theorem controlled_stage {L M : ℝ} (hb : SlopeCap Tilt.back L) (hM : 0 ≤ M) (n : ℕ) :
    ∃ f g : Plane → ℝ, Matched f g ∧
      (∀ p, Tilt.back p-f p ∈ Icc 0 (gap n) ∧ Tilt.back p-g p ∈ Icc 0 (gap n)) ∧
      SlopeCap f (L+1+200*π+100*π*M) ∧ SlopeCap g (L+1+200*π+100*π*M) ∧
      (∀ N : Ruler, 400+M < price N f g ∧ fitsR N f (N.step P Q+gap n) 400) ∧
      ∀ (N : Ruler) (e : ℝ), gap n/2 ≤ e → N.norm (1+e) (1-e) = N.diag →
        ∀ d b, fitsR N f d b ↔ N.step P Q ≤ d ∧ 400 ≤ b := by
  obtain ⟨A,hA⟩ := Tilt.choose (half_pos (gap_pos n))
  obtain ⟨K,hK⟩ := has_cap (A.admissible Linear.cover)
  obtain ⟨a,ha,ha',ht,hs⟩ := depth_choice hb.1 hK.1 n
  obtain ⟨k,hk,hlo,hhi⟩ := turn_count ha ha' hM
  have ha6 : a ∈ Icc (0:ℝ) 6 := ⟨ha.le,by linarith⟩
  let B := train k ha6
  have hm := A.matched B (A.separated hk ha6 (by linarith))
  have hc : SlopeCap (A.mapH B) (L+1+200*π+100*π*M) := by
    apply bigger_cap (A.cap_train hb hK ha6 hs k)
    linarith [mul_le_mul_of_nonneg_left hhi Real.pi_pos.le]
  refine ⟨_,_,hm,?_,hc,Linear.turn_cap hc,?_,fun _ _ h => A.full_record B (hA.trans h)⟩
  · intro p
    exact ⟨Icc_subset_Icc_right ht (A.plane_close k ha6 p),
      Icc_subset_Icc_right ht (A.turned_close k ha6 p)⟩
  intro N
  refine ⟨?_, A.close_distance B N (by linarith)⟩
  refine lt_of_lt_of_le (show 400+M < 400+2*k*a-1/100 by linarith) (cost_at_least hm ?_)
  intro b d hw
  exact A.forced hk ha6 ((shared_iff (pair_ok hm)).mpr hw)

/-- One smooth reference and one intercept work for every sequence of requirements. -/
theorem controlled_sequence :
    ∃ (h : Plane → ℝ) (C : ℝ), Admissible h ∧ bestPass h = 400 ∧
      (∀ N, price N h h = 400) ∧
      (∀ N d b, fitsR N h d b ↔ N.step P Q ≤ d ∧ 400 ≤ b) ∧
      800 < C ∧ SlopeCap h C ∧ ∀ M : ℕ → ℝ, (∀ n, 0 ≤ M n) →
      ∃ f g : ℕ → Plane → ℝ, ∀ n, Matched (f n) (g n) ∧
        (∀ p, h p-f n p ∈ Icc 0 (gap n) ∧ h p-g n p ∈ Icc 0 (gap n)) ∧
        SlopeCap (f n) (C+100*π*M n) ∧ SlopeCap (g n) (C+100*π*M n) ∧
        (∀ N : Ruler, 400+M n < price N (f n) (g n) ∧
          fitsR N (f n) (N.step P Q+gap n) 400) ∧
        ∀ (N : Ruler) (e : ℝ), gap n/2 ≤ e → N.norm (1+e) (1-e) = N.diag →
          ∀ d b, fitsR N (f n) d b ↔ N.step P Q ≤ d ∧ 400 ≤ b := by
  obtain ⟨L,hb⟩ := has_cap Tilt.back_ok
  have hc : SlopeCap Tilt.back (L+1+200*π) :=
    bigger_cap hb (by linarith [Real.pi_pos])
  refine ⟨Tilt.back,_,Tilt.back_ok,Tilt.back_pass,Tilt.back_price,Tilt.plain_record,
    necessary Tilt.back_ok hc,hc,?_⟩
  intro M hM
  choose f g hs using fun n => controlled_stage hb (hM n) n
  exact ⟨f,g,hs⟩

end Sharp
end Grooves
