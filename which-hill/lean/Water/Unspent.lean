import Water.WaterLevel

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


open scoped NNReal
open Thread (finiteAt lip_to_bv)
variable {f : Plane → ℝ}

theorem dry_bridge (hf : Admissible f) (ha : 0 < a) (h : finiteAt f a) :
    Nonempty (Bridge (core room (f ∘ chart) a) (f ∘ chart) A B) := by
  obtain ⟨X,Y,hw,hi,hv⟩ := h
  obtain ⟨T,ht,hw',hk⟩ := restep hw hv
  let p := (fun t => (X t,Y t)) ∘ T
  let γ := chart.symm ∘ p
  have hl : LipschitzOnWith _ γ times := chart.symm.lipschitz.lipschitzOnWith.comp hk
    (mapsTo_univ _ _)
  have hin : MapsTo p times frame := fun _ h => walk_in hw' h
  have hc : ∀ t ∈ times, γ t ∈ core room (f ∘ chart) a := by
    intro t h
    have low := hi (T t) (ht.maps h)
    simp only [core,room,mem_setOf_eq,mem_preimage,Function.comp_apply,γ,p,
      chart.apply_symm_apply]
    refine ⟨?_,low⟩
    by_contra hn
    exact (ha.trans_le low).ne (hf.rim _ (hin h) hn).symm
  obtain ⟨C,hC⟩ := frame_compact.exists_bound_of_continuousOn
    (hf.smooth.continuous_fderiv (by simp)).continuousOn
  have hr : LipschitzOnWith (C.toNNReal) f frame :=
    frame_convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (𝕜 := ℝ) (fun x _ => hf.smooth.differentiable (by simp) x)
      (fun x hx => NNReal.coe_le_coe.mp ((hC x hx).trans (le_max_left _ _)))
  have he : (f ∘ chart) ∘ γ = f ∘ p := by ext t;simp [γ]
  have hc' := hr.comp hk hin
  change LipschitzOnWith _ (f ∘ p) times at hc'
  rw [← he] at hc'
  refine ⟨⟨γ,?_,?_,fun _ ht => hc _ ht,_,_,hl,hc'⟩⟩
  · simp [γ,p,ht.start,A,hw.2.2.1,hw.2.2.2.1]
  · simp [γ,p,ht.finish,B,hw.2.2.2.2.1,hw.2.2.2.2.2.1]


theorem dry_trail (hf : Admissible f) (ha : 0 < a) (h : finiteAt f a) (hd : 800-a < d) :
    ∃ b < d, Nonempty (Trail (core room (f ∘ chart) a) (f ∘ chart) A B b) := by
  obtain ⟨D⟩ := dry_bridge hf ha h
  have hp := D.at_first.1
  have hq := D.at_last.1
  rw [D.first] at hp
  rw [D.last] at hq
  refine escape_dry (square_control hf).toRegion D
    (fun _ hw h' => no_extra (square_control hf) id_modulus osgood_id hp hq
      (fun _ => square_peaks hf) hw (ha.trans h')) ?_
  simpa only [Function.comp_apply,A,chart.apply_symm_apply,hf.left] using hd

/-- The same walk is dry throughout, of finite map length, and
within the total descent allowance. -/
def paid (f : Plane → ℝ) (a d : ℝ) : Prop :=
  ∃ X Y, Walk X Y ∧ (∀ t ∈ times, a ≤ f (X t,Y t)) ∧
    BoundedVariationOn (fun t => (X t,Y t)) times ∧ Within (fun t => f (X t,Y t)) d

theorem trail_paid (T : Trail (core room (f ∘ chart) a) (f ∘ chart) A B b) :
    paid f a b := by
  let p := chart ∘ T.itinerary
  obtain ⟨K,hK⟩ := T.finite_speed
  have hl : LipschitzOnWith _ p times := chart.lipschitz.lipschitzOnWith.comp hK
    (mapsTo_univ _ _)
  refine ⟨fun t => (p t).1,fun t => (p t).2,?_,fun _ ht => (T.travel ht).2,
    lip_to_bv hl,T.within⟩
  refine ⟨hl.continuousOn.fst,hl.continuousOn.snd,?_,?_,?_,?_,fun _ ht => ?_⟩
  · simp [p,A]
  · simp [p,A]
  · simp [p,B]
  · simp [p,B]
  have hh := room_in (T.travel ht).1
  exact (show p _ ∈ strip ×ˢ strip by rw [square_eq];exact hh)


theorem affordable (hf : Admissible f) (h : paid f a b) :
    finiteAt f a ∧ 800-bestPass f ≤ b := by
  obtain ⟨X,Y,hw,hi,hv,hb⟩ := h
  exact ⟨⟨X,Y,hw,hi,hv⟩,square_lower hf hw hb⟩

/-- At every fixed waterline where *any* finite crossing is possible,
even if this is exactly the best pass height, every strict budget above
the unavoidable drop can be met without going any lower. -/
theorem fixed_floor (hf : Admissible f) :
    (∃ b < d, paid f a b) ↔ finiteAt f a ∧ 800-bestPass f < d := by
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨(affordable hf h).1,(affordable hf h).2.trans_lt hb⟩
  rintro ⟨h,hd⟩
  have hle : a ≤ bestPass f := by
    obtain ⟨X,Y,hw,hi,_⟩ := h
    exact le_csSup (floors_bdd f) ⟨X,Y,hw,hi⟩
  rcases hle.eq_or_lt with rfl|hlt
  · obtain ⟨b,hb,⟨T⟩⟩ := dry_trail hf (pass_inside hf).1 h hd
    exact ⟨b,hb,trail_paid T⟩
  obtain ⟨b,hb,X,Y,hw,hb',⟨_,hl⟩,_⟩ := almost hf (lt_min hd (by linarith : 800-bestPass f < 800-a))
  refine ⟨b,(lt_min_iff.mp hb).1,X,Y,hw,?_,lip_to_bv hl,hb'⟩
  intro t ht
  have hh := includes_drop hb' ht
  rw [hw.2.2.1,hw.2.2.2.1,hf.left] at hh
  linarith [(lt_min_iff.mp hb).2]

theorem infimum (hf : Admissible f) (h : finiteAt f a) :
    sInf {d | paid f a d} = 800-bestPass f :=
  cut (fun _ h' => (affordable hf h').2) (fun _ hd => (fixed_floor hf).mpr ⟨h,hd⟩)

theorem almost_exact (hf : Admissible f) (hs : bestPass f = 400) (h : finiteAt f 400)
    (he : 0 < a) : ∃ b < 400+a, paid f 400 b :=
  (fixed_floor hf).mpr ⟨h,by linarith⟩

end Water.FixedFloor
