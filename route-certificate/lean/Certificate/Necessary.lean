import Certificate.Pass

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate.Sample

variable {ε δ x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


local notation "S" => Real.smoothTransition

theorem small_gate (h : Small a δ ε) {p : Plane}
    (hy : crossY n p = δ) (hv : 388 ≤ mapHill n a δ ε p) :
    radius p < 0.1 := by
  let q := (wind n).map p
  have hq : q.2 = δ := hy
  have hp : 388 ≤ hill a δ ε (q.1,δ) := by
    rw [show (q.1,δ) = q by rw [← hq]]
    exact hv
  have hu : |q.1-1.5| < 0.05 := by
    by_contra! hh
    rw [hill,shifted_sill h,sign,sill_flat 0 hh] at hp
    have h' := mul_le_of_le_one_left (by linarith [h.upper] : 0 ≤ 388-ε) (edge_le q.1)
    linarith [h.lower]
  rw [← radius_wind n p]
  change radius q < 0.1
  have hr := circle q
  rw [hq] at hr
  nlinarith [(abs_lt.mp hu).1,(abs_lt.mp hu).2,h.pos,h.inside,h.cap,
    show δ < 0.05 from h.inside.trans h.cap]

/-- Read the walk backwards. Before it reaches the new narrow opening
the transformed ordinate must still be positive. One half suffices. -/
theorem necessary (hn : 0 < n) (h : Small a δ ε)
    (hf : fitsR N (mapHill n a δ ε) d 412) : 0.8*n-0.4 ≤ d := by
  obtain ⟨T,w,hw,hc⟩ := hf
  let p := fun s => T.go (d-s)
  have hp : Continuous p := (continuous_journey T).comp (continuous_const.sub continuous_id)
  have hp0 : p 0 = Q := by simp only [p,sub_zero,T.stop]
  have hpd : p d = P := by simp only [p,sub_self,T.start]
  have pace (s t) (h : s ≤ t) : |(p s).1-(p t).1| ≤ t-s := by
    rw [abs_sub_comm]
    exact (N.horiz _ _).trans
      ((T.speed _ _ (show d-t ≤ d-s by linarith)).trans_eq (by ring))
  have mouth (s) (hs : s ∈ Icc (0:ℝ) d) (hy : crossY n (p s) = δ) : radius (p s) < 0.1 := by
    apply small_gate h hy
    have hh : d-s ∈ Icc (0:ℝ) d := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    have hl := (hc 0 (d-s) le_rfl hh.1 hh.2).2
    rw [Function.comp_apply,Function.comp_apply,T.start,
      show mapHill n a δ ε P = 800 from (map_properties h n).1.left] at hl
    unfold p
    linarith [(hc (d-s) d hh.1 hh.2 le_rfl).1]
  let Y := crossY n ∘ p
  have hyc : Continuous Y := (cross_cont _).comp hp
  have h0 : Y 0 = 1 := by simp only [Y,Function.comp_apply,crossY,hp0,Q,(wind n).right]
  have hd : Y d = -1 := by simp only [Y,Function.comp_apply,crossY,hpd,P,(wind n).left]
  obtain ⟨s,hs,hy⟩ := intermediate_value_Icc' T.nonneg hyc.continuousOn
    (show δ ∈ Icc (Y d) (Y 0) from ⟨by linarith [h.pos],by linarith [h.inside,h.cap]⟩)
  have hb : 0.4 ≤ radius (p 0) := by rw [hp0];exact inside_box.right
  obtain ⟨t,ht,he,hout⟩ := entry hp hs.1 hb (mouth s hs hy)
  have side (u) (hu : u ∈ Icc (0:ℝ) t) : (-1)*crossY n (p u) < 0 := by
    by_contra! h'
    have hl : Y u ≤ δ := by change crossY n (p u) ≤ δ; linarith [h.pos]
    obtain ⟨v,hv,hy'⟩ := intermediate_value_Icc' hu.1 hyc.continuousOn
      (show δ ∈ Icc (Y u) (Y 0) from ⟨hl,by linarith [h.inside,h.cap]⟩)
    linarith [mouth v ⟨hv.1,hv.2.trans (hu.2.trans (ht.2.trans hs.2))⟩ hy',
      hout v ⟨hv.1,hv.2.trans hu.2⟩]
  obtain ⟨u,hu,_,hl⟩ := count_marks (a:=0) hp pace (by norm_num : |(-1:ℝ)| = 1)
    hb he ht.1 hout side (fun _ h _ _ => h.1) (2*n-1) (by omega)
  rw [Nat.cast_sub (by omega)] at hl
  push_cast at hl
  linarith [hu.2,ht.2,hs.2]

end Route.Gate.Sample
