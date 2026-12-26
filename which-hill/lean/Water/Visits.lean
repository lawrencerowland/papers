import Water.Waste

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Fare
open Paired Paired.Sard

open Last RootRidge FixedFloor
open scoped NNReal

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


variable {R : ℝ}

theorem later {g : ℝ → ℝ} {s t w : ℝ} (h : Within g (400+d)) (h₀ : g (-1) = 800)
    (hs : g s ≤ 400) (ha : -1 ≤ s) (hb : s ≤ t) (hc : t ≤ w) (hd : w ≤ 1) :
    g t ≤ g w + d := by
  let τ : ℕ → ℝ := fun i => match i with
    | 0 => -1
    | 1 => s
    | 2 => t
    | 3 => w
    | _ => 1
  have hm : Monotone τ := by
    apply monotone_nat_of_le_succ
    rintro (_|_|_|_|n)
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact le_rfl
  have he := h 4 τ hm rfl rfl
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,τ,h₀] at he
  linarith [le_max_left (800-g s) 0,le_max_right (g s-g t) 0,
    le_max_left (g t-g w) 0,le_max_right (g w-g 1) 0]

/-- First times of reaching each row. V is the distance budget used
by that time on a walk at bounded speed. -/
structure Visits (u d R : ℝ) where
  X : ℝ → ℝ
  V : ℝ → ℝ
  dry : ∀ y ∈ times, 400 ≤ bank u (X y,y)
  amount : ∀ y ∈ times, V y ∈ Icc 0 R
  pace : ∀ y ∈ times, ∀ z ∈ times, y ≤ z → |X z-X y| ≤ V z-V y
  shortfall : ∀ y ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, y ≤ z →
    bank u (X y,y) ≤ bank u (X z,z) + d

theorem visits (h : limited (bank u) 400 (400+d) R) : Nonempty (Visits u d R) := by
  obtain ⟨q,hR,hl,hr,hi,hv,hb⟩ := record_iff.mp h
  let p := fun t => (q t).val
  have hc : ContinuousOn p times := by
    apply LipschitzOnWith.continuousOn (K := (R/2).toNNReal)
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hv _ hs _ ht
  have hw : Walk (fun t => (p t).1) (fun t => (p t).2) :=
    ⟨hc.fst,hc.snd,congrArg Prod.fst hl,congrArg Prod.snd hl,congrArg Prod.fst hr,
      congrArg Prod.snd hr,fun t _ => (show p t ∈ strip ×ˢ strip by
        rw [square_eq];exact (q t).property)⟩
  obtain ⟨T,ht,hm,hy⟩ := Thread.first hw
  let X := fun y => (p (T y)).1
  let V := fun y => R/2*(T y+1)
  have hrw (y : ℝ) (k : y ∈ times) : bank u (q (T y)) = bank u (X y,y) := by
    change bank u ((p (T y)).1,(p (T y)).2) = _
    rw [hy _ k]
  refine ⟨⟨X,V,fun y k => (hi _ (ht k)).trans_eq (hrw y k),?_,?_,?_⟩⟩
  · intro y k
    have hs := ht k
    unfold V
    constructor
    · exact mul_nonneg (by positivity) (by linarith [hs.1])
    nlinarith [mul_le_mul_of_nonneg_left hs.2 hR]
  · intro y k z l e
    have hs := hv _ (ht l) _ (ht k)
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hm k l e))] at hs
    exact ((le_max_left ..).trans hs).trans_eq (by unfold V;ring)
  intro y k z l e
  have hk : y ∈ times := ⟨by linarith [k.1],k.2⟩
  have hl' : z ∈ times := ⟨by linarith [l.1],l.2⟩
  have hz : (0:ℝ) ∈ times := by norm_num [times]
  have h₀ : bank u (q (-1)) = 800 := by rw [hl,(RootRidge.valid u).left]
  have hs : bank u (q (T 0)) ≤ 400 := by
    rw [hrw _ hz,← pass_row]
    exact Last.below _ _ (by norm_num [strip])
  rw [← hrw y hk,← hrw z hl']
  exact later hb h₀ hs (ht hz).1 (hm hz hk k.1) (hm hk hl' e) (ht hl').2

end Water.Fare
