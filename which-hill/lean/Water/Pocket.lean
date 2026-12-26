import Water.Carry

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.LocalView
open Paired Paired.Sard

open Last SixCases
open Thread (finiteAt)
open Together (both)

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! Switch the motion off once the first coordinate exceeds twice r.
The entire original motion remains on all rows up to r. -/

def tune (r u x : ℝ) := 99+(u-99)*S (2-x/r)
def narrow (r u : ℝ) (p : Plane) := landscape (tune r u p.1) p

theorem inside (hr : 0 < r) (hx : x ≤ r) (u : ℝ) : tune r u x = u := by
  rw [tune,smoothTransition.one_of_one_le
    (by linarith [div_le_one_of_le₀ hx hr.le] : 1 ≤ 2-x/r)]
  ring

theorem away (hr : 0 < r) (hx : 2*r ≤ x) (u : ℝ) : tune r u x = 99 := by
  rw [tune,smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((le_div_iff₀ hr).mpr hx)),mul_zero,add_zero]

theorem to_left (r x : ℝ) (hu : u ≤ 99) : tune r u x ≤ 99 :=
  add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hu) (smoothTransition.nonneg _))

theorem to_right (r x : ℝ) (hu : 99 ≤ u) : 99 ≤ tune r u x :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) (smoothTransition.nonneg _))

theorem tune_smooth (r u : ℝ) : ContDiff ℝ ∞ (tune r u) := by unfold tune;fun_prop

theorem flexible (r : ℝ) {G : ℝ → Plane → ℝ}
    (hg : ContDiff ℝ ∞ (fun p : ℝ × Plane => G p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => G (tune r p.1 p.2.1) p.2) := by
  have hh : ContDiff ℝ ∞ (fun p : ℝ × Plane => (tune r p.1 p.2.1,p.2)) := by
    unfold tune;fun_prop
  exact hg.comp hh

theorem smooth (r : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × Plane => narrow r p.1 p.2) :=
  flexible r (G := landscape) varies

theorem splice (r u : ℝ) {K : ℝ → Plane → ℝ}
    (hs : ContDiff ℝ ∞ (fun p : ℝ × Plane => K p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : Plane => K (tune r u p.2) p) := by
  have ht : ContDiff ℝ ∞ (fun p : Plane => (tune r u p.2,p)) := by unfold tune;fun_prop
  exact hs.comp ht

def firstLaw (r u : ℝ) : RowLaw where
  setting y := RootRidge.setting (tune r u y) y
  centre y := RootRidge.centre (tune r u y) y
  row _ := RootRidge.row _ _
  centre_limit := by
    intro y hy
    unfold RootRidge.centre RootRidge.wave RootRidge.gain RootRidge.bonus RootRidge.phase tune
    fun_prop (disch := first | exact hy | positivity)
  smooth := splice r u (K := RootRidge.bank) RootRidge.joint

def secondLaw (r u : ℝ) : RowLaw where
  setting y := Thread.setting (tune r u y) y
  centre y := Thread.centre (tune r u y) y
  row _ := Thread.row _ _
  centre_limit := by
    intro y hy
    unfold Thread.centre Thread.wave Thread.gain tune
    fun_prop (disch := first | exact hy | positivity)
  smooth := splice r u (K := Thread.bank) Thread.joint

theorem paint {A B : RowLaw} (h : A.setting x = B.setting x) (y : ℝ) :
    A.terrain (x,y) = B.terrain (x,y) := by
  rw [A.fibre,B.fibre,h]

theorem first_desc (r : ℝ) (hu : u ≤ 99) :
    narrow r u = (firstLaw r u).terrain := by
  funext p
  obtain ⟨x,y⟩ := p
  rw [narrow,left (to_left _ _ hu)]
  exact paint (A := RootRidge.rule (tune r u x)) (B := firstLaw r u) (x := x) rfl y

theorem second_desc (r : ℝ) (hu : 99 ≤ u) :
    narrow r u = (secondLaw r u).terrain := by
  funext p
  obtain ⟨x,y⟩ := p
  rw [narrow,right (to_right _ _ hu)]
  exact paint (A := Thread.rule (tune r u x)) (B := secondLaw r u) (x := x) rfl y

theorem ridge (hr : 0 < r) (u : ℝ) :
    ∃ U V : RowLaw, narrow r u = U.terrain ∧ landscape u = V.terrain ∧ share U V := by
  rcases le_total u 99 with hu|hu
  · refine ⟨firstLaw r u,RootRidge.rule u,first_desc _ hu,left hu,r,hr,fun y hy => ?_⟩
    exact congrArg (fun v => RootRidge.centre v y) (inside hr hy.le u)
  refine ⟨secondLaw r u,Thread.rule u,second_desc _ hu,right hu,r,hr,fun y hy => ?_⟩
  exact congrArg (fun v => Thread.centre v y) (inside hr hy.le u)

end Water.LocalView
