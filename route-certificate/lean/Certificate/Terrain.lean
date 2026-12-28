import Certificate.Error
import Certificate.Allowance
import Certificate.Two
import Climb.Offers
noncomputable section
open Set TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
open Detours.Descent (Account)
namespace Route

variable {N : Ruler} {f h : Plane → ℝ} {a b c d r s α L R K : ℝ}

variable {x z : Pair}

/-- A duration and a declared upper bound for total ascent on the survey. -/
def routes (N : Ruler) (f : Plane → ℝ) : Menu := {x | fitsR N f x.1 x.2}

theorem calibrated (hf : Admissible f) (hh : Admissible h) (e : Drift N f h s) :
    Calibrated N f h s := by
  refine ⟨e,?_⟩
  change h (-1,-1)-f (-1,-1) = h (1,1)-f (1,1)
  rw [hh.left,hf.left,hh.right,hf.right]

theorem shop_exists (N : Ruler) (hf : Admissible f) (K : ℝ) :
    ∃ q, PricesUpTo (routes N f) K q := by
  have he (k w : ℝ) : ∃ x, 0 ≤ k → Wins (routes N f) (hinge k w) x := by
    by_cases hk : 0 ≤ k
    · obtain ⟨e,a,hh,hl⟩ := priced N hf w hk
      exact ⟨(e,a),fun _ => ⟨hh,fun y hy => hl _ _ hy⟩⟩
    exact ⟨(0,0),fun e => (hk e).elim⟩
  choose q hq using he
  exact ⟨q,fun k hk _ w => hq k w hk⟩

theorem adjusted_exists (N : Ruler) (hf : Admissible f)
    (b : ℝ) (ha : 0 ≤ α) (hk : 0 < K) :
    ∃ z, AdjustedWin (routes N f) b α K z := by
  obtain ⟨r,a,h,_⟩ := optimum N hf hk
  let v := optimistic b α K (r,a)
  let M := v*(1+K*α)+K*b
  let F := (Icc (0:ℝ) M ×ˢ Icc (0:ℝ) (M/K)) ∩ routes N f
  have hc : IsCompact F :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (Climb.Map.closed N hf.smooth.continuous)
  have trim (y : Pair) (hy : y ∈ routes N f) (hs : optimistic b α K y ≤ v) : y ∈ F := by
    have hu := (div_le_iff₀ (denom ha hk.le)).mp (max_le_iff.mp hs).2
    exact ⟨in_box hk hy (by unfold M;linarith),hy⟩
  have hr := trim (r,a) h le_rfl
  obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn ⟨_,hr⟩
    (show ContinuousOn (optimistic b α K) F by unfold optimistic;fun_prop)
  refine ⟨p,hp.2,?_⟩
  intro y hy
  rw [adjusted_eq ha hk.le,adjusted_eq ha hk.le]
  rcases le_total (optimistic b α K y) v with he|he
  · exact hm (trim _ hy he)
  exact (hm hr).trans he

theorem real_walk (hf : Admissible f) (h₁ : Robust (routes N f) b α R x) :
    ∃ T : Journey N P Q x.1, climbsAtMost f T x.2 ∧
      ∀ h, Admissible h → Drift N f h (2*α) → climbsAtMost h T b ∧
        ∀ e, ∀ U : Journey N P Q e, climbsAtMost h U b → x.1 ≤ R*e := by
  obtain ⟨⟨T,ht⟩,hs,hr⟩ := h₁
  refine ⟨T,(ascent hf T).mp (T.bill.mpr ht),?_⟩
  intro h hh hd
  have hc := calibrated hf hh hd
  constructor
  · apply (ascent hh T).mp
    apply T.bill.mpr
    apply (T.bill.mp (charge_error hc (T.bill.mpr ht))).bigger
    unfold Safe at hs
    linarith
  intro e U hu
  have he : fitsR N h e b := ⟨U,U.bill.mp ((ascent hh U).mpr hu)⟩
  apply hr (e,b+2*α*e/2) (fit_error hc.symm he)
  unfold Possible
  dsimp
  linarith

theorem continuous_two (hf : Admissible f) (ha : 0 < α) (hk : 1/α ≤ K) (hr : 0 < R)
    (hz : AdjustedWin (routes N f) b α K z)
    (hx : Wins (routes N f) (hinge (1/α) (b-α*(R*adjusted b α K z))) x)
    (h : Accepts b α (R*adjusted b α K z) x) :
    ∃ T : Journey N P Q x.1, climbsAtMost f T x.2 ∧
      ∀ g, Admissible g → Drift N f g (2*α) → climbsAtMost g T b ∧
        ∀ e, ∀ U : Journey N P Q e, climbsAtMost g U b → x.1 ≤ R*e :=
  real_walk hf (((adjusted_two ha hk hr hz hx).2.mpr h).robust)

theorem exact_on_hills (hf : Admissible f) (hk : 0 < K) (hr : 1 ≤ R) (N : Ruler) (b : ℝ) :
    ∃ L x, Quote (routes N f) (test (linear K b) 0) L ∧
      Reports (routes N f) (test (linear K b) ((R-1)*L)) b x ∧
      (x.2 ≤ b ↔ Available (linear K b) (routes N f) b R) ∧
      (x.2 ≤ b → (∃ T : Journey N P Q x.1, climbsAtMost f T b) ∧
        ∀ d, ∀ U : Journey N P Q d, climbsAtMost f U b → x.1 ≤ R*d) := by
  obtain ⟨q,hq⟩ := shop_exists N hf K
  have hw := hq K hk.le le_rfl b
  rw [centred hk.le] at hw
  let L := cost (test (linear K b) 0) (q K b)
  have hl : 0 ≤ L := by
    have hd := (minimum N hw.1).1
    unfold L cost test
    linarith [le_max_right (linear K b (q K b).2) (-(0:ℝ))]
  let m := (R-1)*L
  have e : Continuous (test (linear K b) m) := by unfold test linear;fun_prop
  obtain ⟨d,c,hx,hc⟩ := offer N hf e (test_allowed (linear_mono b hk.le) m).1
  have w : Wins (routes N f) (test (linear K b) m) (d,c) :=
    ⟨hx,fun y hy => hc _ _ hy⟩
  obtain ⟨y,hy⟩ := report_exists w b
  have hs := two (linear_mono b hk.le) (by simp [linear] : linear K b b = 0) hr hl hw.quote hy
  refine ⟨L,y,hw.quote,hy,hs.1,?_⟩
  intro he
  obtain ⟨T,ht⟩ := hy.1.1
  refine ⟨⟨T,(ascent hf T).mp (T.bill.mpr (ht.bigger he))⟩,?_⟩
  intro u U hu
  exact hs.2 he _ (fun _ _ _ => Iff.rfl) (u,b)
    ⟨U,U.bill.mp ((ascent hf U).mpr hu)⟩ le_rfl

end Route
