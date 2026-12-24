import Paired.Columns
/-! §§8, 10–13. The inverse theorem includes all admissible competitors
with the specified height law. The common witnesses also agree on every
column, their outline and their first hits throughout the camera range. -/
noncomputable section
open Set Real MeasureTheory TwoSummits
namespace Paired
open Sard

namespace Layout
variable {S : Set ℝ} (B : Layout S) (s w : S) {y : ℝ}

theorem middle (hy : |y-1| ≤ 1/3) : B.R s y = Slide.hilltop B.M (y-1) := by
  have hl : B.l s ≤ 1/4 := by unfold l Slide.left;linarith [(B.ht s).1]
  have hr : 3/2 ≤ B.r s := by unfold r Slide.right;linarith [B.short',(B.ht s).2]
  rw [← B.part_far s (show y ∈ Icc (B.l s) (B.r s) from
    ⟨by linarith [(abs_le.mp hy).1],by linarith [(abs_le.mp hy).2]⟩),
    Slide.summit,Slide.unchanged (B.good s) hy]

theorem low_changed (hy : y ∈ Icc B.a B.d) (hn : ¬|y-1| ≤ 1/3) :
    B.R s y ≤ 800-8*(800*B.k) := by
  have left_level : B.R s B.a = B.M := end_at (B.part_slope s) B.start
  have right_level : B.R s (B.r s) = B.M := by
    rw [← B.part_far s (right_mem_Icc.mpr (B.lr s).le),r,Slide.after _ (B.good s) le_rfl]
  have foot : B.R s (B.l s) = B.M := by
    rw [← B.part_far s (left_mem_Icc.mpr (B.lr s).le),l,Slide.before _ (B.good s) le_rfl]
  rcases le_total y (B.b s) with ha|ha
  · exact ((B.falling s).antitoneOn ⟨B.start.le,B.ab s⟩ ⟨B.start.le.trans hy.1,ha⟩
      hy.1).trans (left_level.le.trans B.low)
  rcases le_total y (B.l s) with hb|hb
  · exact ((B.rising s).monotoneOn ⟨ha,hb.trans (B.lq s).le⟩ ⟨B.bl s,(B.lq s).le⟩
      hb).trans (foot.le.trans B.low)
  rcases le_total (B.r s) y with hr|hr
  · exact ((B.last_arm s).antitoneOn ⟨(B.qr s).le,(B.rd s).trans B.last.le⟩
      ⟨(B.qr s).le.trans hr,hy.2.trans B.last.le⟩ hr).trans (right_level.le.trans B.low)
  rw [← B.part_far s ⟨hb,hr⟩,Slide.summit]
  apply le_trans _ B.flank
  apply flank_low B.hM
  by_contra! hh
  have he := Slide.stays (B.t s) hh.le
  rw [Slide.inv'] at he
  exact hn (he.symm ▸ hh.le)

theorem screen : Eye.Screen (B.terrain s) (B.terrain w) (800*B.k) := by
  intro x hx y hy hn
  have ha : B.a ≤ y := le_of_not_ge fun h => hn (B.fixed_left s w x ⟨hy.1,h⟩)
  have hd : y ≤ B.d := le_of_not_ge fun h => hn (B.fixed_right s w x ⟨h,hy.2⟩)
  have he : ¬ |y-1| ≤ 1/3 := by
    intro hh
    apply hn
    rw [B.formula,B.formula,B.middle s hh,B.middle w hh]
  refine ⟨B.az.le.trans ha,?_⟩
  rw [B.formula,track_off (B.az.le.trans ha) (by linarith)]
  exact Eye.low hx B.curv (B.low_changed s ⟨ha,hd⟩ he)

theorem near : Eye.Near (B.terrain s) (800*B.k) := by
  intro x hx
  rw [B.formula,track_left,end_at (B.part_near s) (by norm_num),filled,taper_full hx]
  ring

theorem cameras : Eye.Same (B.terrain s) (B.terrain w) :=
  Eye.same (B.admissible s).smooth.continuous (B.admissible w).smooth.continuous
    (mul_pos (by norm_num) B.curv.1) (B.screen s w) (B.screen w s) (B.near s) (B.near w)

end Layout

def Budgets (f : Plane → ℝ) (s : ℝ) :=
  ∀ C : ℝ, (∃ X Y, Walk X Y ∧ Within (fun t => f (X t,Y t)) C) ↔ 800-s ≤ C

/-- A single set of survey records, with an attaining terrain for
each member of S and no other passes even under the height law alone. -/
def Realised (S : Set ℝ) (μ : Measure ℝ) :=
  choices μ = S ∧ ∃ F : S → Plane → ℝ,
    (∀ s, Admissible (F s) ∧ Measure.map (F s) ground = μ ∧ bestPass (F s) = s.val ∧
      s.val ∈ floors (F s) ∧ Budgets (F s) s.val) ∧
    ∀ s w, Columns (F s) (F w) ∧ Outlines (F s) (F w) ∧ Eye.Same (F s) (F w)

theorem realise {S : Set ℝ} (h : Thin S) : ∃ μ, Realised S μ := by
  obtain ⟨B⟩ := Layout.exists_layout h
  let w : S := ⟨B.M,B.top.1⟩
  let μ := Measure.map (B.terrain w) ground
  have law (s : S) : Measure.map (B.terrain s) ground = μ :=
    (B.columns s w).law (B.admissible s).smooth.continuous (B.admissible w).smooth.continuous
  refine ⟨μ,Subset.antisymm (B.exclude w) ?_,B.terrain,?_,?_⟩
  · intro x hx
    exact ⟨B.terrain ⟨x,hx⟩,B.admissible _,law _,B.pass _⟩
  · intro s
    refine ⟨B.admissible s,law s,B.pass s,?_,B.descent s⟩
    obtain ⟨X,Y,hw,hb⟩ := (B.descent s _).mpr le_rfl
    refine ⟨X,Y,hw,?_⟩
    intro t ht
    have hu := includes_drop hb ht
    rw [hw.2.2.1,hw.2.2.2.1,(B.admissible s).left] at hu
    linarith
  exact fun s v => ⟨B.columns s v,(B.columns s v).outlines (B.admissible s)
    (B.admissible v),B.cameras s v⟩

theorem inverse_theorem :
    (∀ μ, BoxZero (choices μ)) ∧
    (∀ S : Set ℝ, IsCompact S → S.Nonempty → S ⊆ Ioo (0:ℝ) 800 → BoxZero S →
      ∃ μ, Realised S μ) :=
  ⟨choices_box,fun _ hc hn hb hs => realise ⟨hc,hn,hb,hs⟩⟩

theorem uncountable_choices :
    ∃ μ, Realised digitSet μ ∧ ¬(choices μ).Countable ∧
      ∀ a b, Icc a b ⊆ choices μ → b ≤ a := by
  have hi : digitSet ⊆ Ioo (0:ℝ) 800 := by
    intro y hy
    have he := digit_range hy
    exact ⟨by linarith [he.1],by linarith [he.2]⟩
  obtain ⟨μ,h⟩ := realise (S := digitSet) ⟨digit_compact,range_nonempty _,hi,digit_box⟩
  exact ⟨μ,h,by rw [h.1];exact digit_uncountable,fun _ _ => no_interval μ⟩

end Paired
