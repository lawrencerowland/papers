import Certificate.Through
import Certificate.Direct

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate

variable {ε x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


def crossY (n : ℕ) (p : Plane) := ((wind n).map p).2

theorem cross_cont (n : ℕ) : Continuous (crossY n) :=
  (wind n).map.continuous.snd

theorem radius_cont : Continuous radius :=
  (xy.symm.continuous.sub continuous_const).norm

theorem squeezed (he : ε ∈ Icc (0:ℝ) 1) {p : Plane}
    (h : 388-ε < terrain n ε p) (hy : crossY n p = 0) :
    radius p < 0.05 := by
  let q := (wind n).map p
  have hq : q.2 = 0 := hy
  have hp : 388-ε < base ε (q.1,0) := by rw [← hq];exact h
  have hu : |q.1-1.5| < 0.05 := by
    by_contra! hh
    rw [row_mid,sill_flat ε hh] at hp
    exact (not_le.mpr hp) (mul_le_of_le_one_left (by linarith [he.2]) (edge_le _))
  rw [← radius_wind n p]
  change radius q < 0.05
  have hr := circle q
  rw [hq] at hr
  nlinarith [abs_lt.mp hu |>.1,abs_lt.mp hu |>.2]

theorem all_above (he : ε ∈ Icc (0:ℝ) 1) (hb : b < 412+ε)
    {T : Climb.Map.Journey N P Q d} (ht : Account (terrain n ε ∘ T.go) 0 d b)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) d) : 388-ε < terrain n ε (T.go s) := by
  obtain ⟨w,hw,hf⟩ := ht
  have hh := (hf 0 s le_rfl hs.1 hs.2).2
  rw [Function.comp_apply,Function.comp_apply,T.start,
    show terrain n ε P = 800 from (smooth_terrain n he).left] at hh
  linarith [(hf s d hs.1 hs.2 le_rfl).1]

theorem continuous_journey (T : Climb.Map.Journey N P Q d) : Continuous T.go := by
  apply LipschitzWith.continuous (K:=1)
  refine LipschitzWith.of_dist_le_mul (fun s t => ?_)
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  exact (step_dist N _ _).trans (T.bound _ _)

theorem crossing_time (T : Climb.Map.Journey N P Q d) (n : ℕ) :
    ∃ s ∈ Icc (0:ℝ) d, crossY n (T.go s) = 0 := by
  have hz : 0 ∈ Icc (crossY n (T.go 0)) (crossY n (T.go d)) := by
    rw [T.start,T.stop]
    simp only [P,Q,crossY,(wind n).left,(wind n).right]
    norm_num
  exact intermediate_value_Icc T.nonneg
    ((cross_cont n).comp (continuous_journey T)).continuousOn hz

/-- Stop on first reaching the inner radius, where the full angle has
been applied. A zero of the transformed y-coordinate is impossible so far. -/
theorem entry {p : ℝ → Plane} (hp : Continuous p)
    (hd : 0 ≤ d) (h0 : 0.4 ≤ radius (p 0)) (he : radius (p d) < 0.1) :
    ∃ t ∈ Icc (0:ℝ) d, radius (p t) = 0.2 ∧
      ∀ s ∈ Icc (0:ℝ) t, 0.2 ≤ radius (p s) := by
  let r := radius ∘ p
  have hr : Continuous r := radius_cont.comp hp
  have ha : 0.4 ≤ r 0 := h0
  have hb : r d < 0.1 := he
  let K := Icc (0:ℝ) d ∩ r ⁻¹' Iic (0.2:ℝ)
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_Iic.preimage hr)
  obtain ⟨t,ht,hm⟩ := hk.exists_isMinOn
    (show K.Nonempty from ⟨d,⟨hd,le_rfl⟩,show r d ≤ 0.2 by linarith⟩)
    continuous_id.continuousOn
  have low : r t ≤ 0.2 := ht.2
  obtain ⟨a,has,hra⟩ := intermediate_value_Icc' ht.1.1 hr.continuousOn
    (show (0.2:ℝ) ∈ Icc (r t) (r 0) from ⟨low,by linarith⟩)
  have hta : t ≤ a := hm (show a ∈ K from ⟨⟨has.1,has.2.trans ht.1.2⟩,hra.le⟩)
  have ha' : r t = 0.2 := (congrArg r (le_antisymm hta has.2)).trans hra
  refine ⟨t,ht.1,ha',?_⟩
  intro s hs
  change 0.2 ≤ r s
  by_contra! hl
  have hts : t ≤ s := hm (show s ∈ K from ⟨⟨hs.1,hs.2.trans ht.1.2⟩,hl.le⟩)
  rw [le_antisymm hs.2 hts,ha'] at hl
  exact lt_irrefl _ hl

end Route.Gate
