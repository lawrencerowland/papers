import Climb.Prices
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Map


variable {x y u v d a b s t c r M η : ℝ} {f g : Plane → ℝ} {k : ℕ} {i j : Bool}
variable {N : Ruler} {p q z : Plane}

open Climb.Ring

theorem long_road (he : Small η) (n : ℕ) (hb : fitsR N (land (n+1) η true) d c)
    (hc : c < 412+44*η) : 1.4*(n:ℝ) ≤ d := by
  obtain ⟨T,hT⟩ := hb
  have pace (a s) (h : a ≤ s) : |(T.slow.go a).1 - (T.slow.go s).1| ≤ 0.5*(s-a) := by
    have hh := T.speed (a/2) (s/2) (by linarith)
    apply le_trans (N.horiz _ (((T.go (a/2)).2)-((T.go (s/2)).2)))
    exact hh.trans (by linarith)
  obtain ⟨s,hs,_,_,hl⟩ := reach_turn (T := T.slow) (k := n+1) (c := c) he
    (T.equiv.mp (T.bill.mpr hT)) hc (by norm_num) pace (2*n) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hl
  linarith [hs.2]

theorem bounds_at (N : Ruler) (he : Small η) (n : ℕ) (ha : 412 ≤ a) (hu : a < 412+44*η) :
    ∃ d e, shortestR N (land (n+1) η false) a d ∧ shortestR N (land (n+1) η true) a e ∧
      d ≤ 8.2 ∧ 1.4*(n:ℝ) ≤ e := by
  have A := from_road N ((fits_iff.mp (short_walk he (n+1))).bigger ha)
  have B := from_road N ((fits_iff.mp (common_walk (n+1) he true)).bigger
    (show 400 ≤ a by linarith))
  obtain ⟨d,hd⟩ := attained (Ring.smooth _ _ _).continuous (show fitsR N _ 8.2 a from A)
  obtain ⟨e,he'⟩ := attained (Ring.smooth _ _ _).continuous (show fitsR N _ _ a from B)
  exact ⟨d,e,hd,he',hd.2 _ A,long_road he n he'.1 hu⟩

theorem select {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 0.001) :
    ∃ n : ℕ, scaled (ε/40) (n+1) ∧ 0.05/ε ≤ 1.4*(n:ℝ) := by
  let n := ⌈1/(28*ε)⌉₊
  have h := hε.1
  have h₁ : 1/(28*ε) ≤ n := Nat.le_ceil _
  have h₂ : (n:ℝ) < 1/(28*ε)+1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ := (div_le_iff₀ (by positivity : 0 < 28*ε)).mp h₁
  have h₄ := (lt_div_iff₀ (by positivity : 0 < 28*ε)).mp
    (show (n:ℝ)-1 < 1/(28*ε) by linarith)
  refine ⟨n,?_,(div_le_iff₀ h).mpr (by linarith)⟩
  unfold scaled
  rw [Nat.cast_succ]
  linarith [hε.2]


def agreementAll (f g : Plane → ℝ) := paired f g ∧ ∀ N : Ruler, shareR N f g

theorem together {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 0.001) :
    ∃ f g, agreementAll f g ∧ (∀ p, |f p-g p| ≤ 2.5*ε) ∧
      ∀ N : Ruler, ∀ b ∈ Icc 412 (412+ε), ∃ d e, shortestR N f b d ∧ shortestR N g b e ∧
        d ≤ 8.2 ∧ 0.05/ε ≤ e := by
  obtain ⟨n,hn,hl⟩ := select hε
  have he : Ring.Small (ε/40) := ⟨by linarith [hε.1],by linarith [hε.2]⟩
  have h₁ : Narrow (ε/40) (n+1) := by unfold Narrow;unfold scaled at hn; linarith
  refine ⟨_,_,⟨all_equal he h₁,fun N => every N he hn false true⟩,fun p => ?_,?_⟩
  · linarith [small_change he (n+1) false true p]
  intro N b hb
  obtain ⟨d,e,hd,he',hd',he''⟩ := bounds_at N he n hb.1 (by linarith [hb.2,hε.1])
  exact ⟨d,e,hd,he',hd',hl.trans he''⟩

theorem unbounded {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ f g, agreementAll f g ∧ (∀ p, |f p-g p| < δ) ∧
      ∀ N : Ruler, ∃ d e, shortestR N f 412 d ∧ shortestR N g 412 e ∧ d ≤ 8.2 ∧ K*d < e := by
  obtain ⟨ε,hε,hε'⟩ := exists_between (show 0 < min (0.001:ℝ) (min (δ/3) (0.05/(9*K)))
    from lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hε'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  obtain ⟨f,g,hp,hh,hu⟩ := together (show ε ∈ Ioc (0:ℝ) 0.001 from ⟨hε,h₁.le⟩)
  refine ⟨f,g,hp,fun p => (hh p).trans_lt (by linarith),?_⟩
  intro N
  obtain ⟨d,e,hd,he,hd',he'⟩ := hu N 412 ⟨le_rfl,by linarith⟩
  have hk := (lt_div_iff₀ (by positivity : 0 < 9*K)).mp h₄
  refine ⟨d,e,hd,he,hd',?_⟩
  exact lt_of_lt_of_le (show K*d < 0.05/ε from lt_trans
    (by nlinarith : K*d < 9*K) ((lt_div_iff₀ hε).mpr (by linarith))) he'

end Climb.Map
