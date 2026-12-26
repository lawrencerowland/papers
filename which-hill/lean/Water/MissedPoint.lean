import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Pi.Bounds
import Water.TimeTree

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
namespace Survey
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}

variable {i j h w M : ℝ}

/-! Even a whole second column of values can agree. -/

theorem second_reply (hM : 0 < M) (ha : 0 < a) (ha' : a ≤ M⁻¹)
    (hx : x ≤ a ∨ 2*b ≤ x) :
    ∃ k ≥ M, ∀ t ∈ Ioo a b, ∀ s ∈ Ioo a b,
      Compass.index t ∈ zone → Compass.index s ∈ zone →
      Track.wave k (Compass.index t) = Track.wave k (Compass.index s) →
      ∀ y, film t (x,y) = film s (x,y) := by
  rcases mode_case hx with he|⟨hp,hq⟩
  · exact ⟨M,le_rfl,fun _ ht _ hs _ _ _ y =>
      (unchanged ha ht he y).trans (unchanged ha hs he y).symm⟩
  have hk := (le_inv_comm₀ hp hM).mp (hq.trans ha')
  refine ⟨_,hk,fun t ht s hs hu hv he y => ?_⟩
  rw [Compass.full (p:=(x,y)) (hq.trans_lt ht.1) (ha.trans ht.1),
      Compass.full (p:=(x,y)) (hq.trans_lt hs.1) (ha.trans hs.1)]
  exact same_last hu hv he y

theorem together {D : Set ℝ} (hM : 1000000 ≤ M) (hw : repeats M)
    (hD : scarce D 0.03602) (ha : 0 < a) (hb : Room 2 a M⁻¹)
    (p : Plane) (next : ℝ → ℝ) :
    ∃ t > a, ∃ s > a,
      Compass.index t ∈ zone ∧ Compass.index s ∈ zone ∧
      Compass.index t ∉ D ∧ Compass.index s ∉ D ∧ Compass.index t ≠ Compass.index s ∧
      film t p = film s p ∧ ∀ y, film t (next (film t p),y) = film s (next (film s p),y) := by
  have hp : 0 < M := by linarith
  have hm := inv_anti₀ (by norm_num : (0:ℝ)<1000000) hM
  obtain ⟨b,c,hab,hbc,hc,hp',hr⟩ := hb p.1
  have hb' := ha.trans_le hab
  obtain ⟨F,hF,w,he⟩ := first_reply hb' (hbc.le.trans (hc.trans hm)) hp' p.2
  obtain ⟨d,r,hbd,hdr,hr',hx,chooseTime⟩ := hr (next w)
  obtain ⟨k,hk,hh⟩ := second_reply hp (hb'.trans_le hbd)
    (hdr.le.trans (hr'.trans hc)) hx
  obtain ⟨u,hu,huD,huF,v,hv,hvD,hvF,hne,hsame⟩ := hw D F hD hF k hk
  obtain ⟨t,ht,hu'⟩ := chooseTime _ hu
  obtain ⟨s,hs,hv'⟩ := chooseTime _ hv
  have ht' : t ∈ Ioo b c := ⟨hbd.trans_lt ht.1,ht.2.trans_le hr'⟩
  have hs' : s ∈ Ioo b c := ⟨hbd.trans_lt hs.1,hs.2.trans_le hr'⟩
  subst u v
  have h₁ : film t p = w := he _ ht' hu huF
  have h₂ : film s p = w := he _ hs' hv hvF
  refine ⟨t,hab.trans_lt ht'.1,s,hab.trans_lt hs'.1,hu,hv,huD,hvD,hne,
    h₁.trans h₂.symm,?_⟩
  rw [h₁,h₂]
  exact hh t ht s hs hu hv hsame

theorem blocked (h : Compass.index t ∈ zone) : 400 ∉ floors (film t) :=
  fun hc => by linarith [(tells t).1.mp hc,h.1]

end Survey
end Water.Track
