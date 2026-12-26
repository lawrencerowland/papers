import Water.Barrier

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Last
open Paired Paired.Sard

local notation "S" => Real.smoothTransition

variable {u v x y z : ℝ}

def quiet (t : ℝ) := west t + S (2*t-1)
theorem quiet_left (hy : y ≤ 0) : quiet y = west y := by
  rw [quiet,smoothTransition.zero_of_nonpos (by linarith : 2*y-1 ≤ 0),add_zero]
theorem quiet_right (hy : 0 ≤ y) : quiet y = east 0 y := by
  simp [quiet,east,west,hy]

theorem footpath : Walk quiet id := by
  refine ⟨(show Continuous quiet by unfold quiet west;fun_prop).continuousOn,
    continuousOn_id,?_,rfl,?_,rfl,?_⟩
  · rw [quiet_left (by norm_num),west_mark]
  · rw [quiet_right (by norm_num),east_mark]
  intro t ht
  refine ⟨?_,show t ∈ strip from ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  rcases le_total t 0 with h|h
  · rw [quiet_left h];exact west_in t
  rw [quiet_right h];exact east_in _ _

theorem quiet_level (t : ℝ) : raw 0 (quiet t,t) = level t := by
  rcases le_total t 0 with h|h
  · rw [quiet_left h];exact west_top 0 h
  rw [quiet_right h];exact east_top 0 h

theorem tail_drop (hx : x ∈ times) (hy : y ∈ times) (h : x ≤ y) :
    max (level x - level y) 0 ≤ level (min x 0) - level (min y 0) := by
  rcases le_total y 0 with he|he
  · rw [min_eq_left he,min_eq_left (h.trans he)]
    exact max_le le_rfl (sub_nonneg.mpr
      (down_b.antitoneOn ⟨hx.1,h.trans he⟩ ⟨hy.1,he⟩ h))
  rw [min_eq_right he]
  rcases le_total x 0 with hg|hg
  · rw [min_eq_left hg,pass_row]
    exact max_le (sub_le_sub_left (bridge hy) _) (sub_nonneg.mpr (bridge hx))
  rw [min_eq_right hg,sub_self]
  exact max_le (sub_nonpos.mpr (up_c.monotoneOn ⟨hg,hx.2⟩ ⟨he,hy.2⟩ h)) le_rfl

def feasible (g : Plane → ℝ) (d : ℝ) :=
  ∃ X Y, Walk X Y ∧ Within (fun t => g (X t,Y t)) d

theorem exact_bill : feasible (raw 0) 400 := by
  refine ⟨quiet,id,footpath,?_⟩
  intro n τ hm ha hb
  let f := fun i => level (min (τ i) 0)
  have hr (i : ℕ) (hi : i ≤ n) : τ i ∈ times :=
    ⟨ha ▸ hm (Nat.zero_le i),hb ▸ hm hi⟩
  refine le_trans (b := ∑ i ∈ Finset.range n, (f i - f (i+1))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    have ht := Finset.mem_range.mp hi
    simp only [id,quiet_level]
    exact tail_drop (hr i ht.le) (hr _ ht) (hm (Nat.le_succ i))
  rw [Finset.sum_range_sub']
  norm_num [f,ha,hb]

theorem walk_floor {g : Plane → ℝ} (hg : Admissible g) (hd : feasible g x) :
    800-x ∈ floors g := by
  obtain ⟨X,Y,hw,hb⟩ := hd
  refine ⟨X,Y,hw,?_⟩
  intro t ht
  have hl := includes_drop hb ht
  rw [hw.2.2.1,hw.2.2.2.1,hg.left] at hl
  linarith

theorem equality (u : ℝ) :
    (400 ∈ floors (raw u) ↔ u = 0) ∧ (feasible (raw u) 400 ↔ u = 0) := by
  have h (hf : feasible (raw u) 400) : (400:ℝ) ∈ floors (raw u) := by
    convert walk_floor (valid u) hf using 1
    norm_num
  have hu (hc : (400:ℝ) ∈ floors (raw u)) : u = 0 := by
    by_contra hn
    exact no_crossing hn hc
  exact ⟨⟨hu,fun he => h (he.symm ▸ exact_bill)⟩,
    ⟨fun hb => hu (h hb),fun he => he.symm ▸ exact_bill⟩⟩


def alternatives (g : Plane → ℝ) (u : ℝ) :=
  Admissible g ∧ link g 400 ∧ bestPass g = 400 ∧
  (∀ a : ℝ, a ∈ floors g ↔ a < 400 ∨ (a = 400 ∧ u = 0)) ∧
  (∀ d : ℝ, feasible g d ↔ 400 < d ∨ (d = 400 ∧ u = 0))

theorem complete {g : Plane → ℝ} (hg : Admissible g) (hl : link g 400)
    (hp : bestPass g = 400) (he : (400 ∈ floors g ↔ u = 0) ∧ (feasible g 400 ↔ u = 0)) :
    alternatives g u := by
  refine ⟨hg,hl,hp,?_,?_⟩
  · intro a
    constructor
    · intro ha
      have hk : a ≤ 400 := (le_csSup (floors_bdd _) ha).trans_eq hp
      rcases hk.eq_or_lt with rfl|h
      · exact Or.inr ⟨rfl,he.1.mp ha⟩
      exact Or.inl h
    rintro (h|⟨rfl,h⟩)
    · exact less hg (by norm_num) hl h
    exact he.1.mpr h
  intro d
  constructor
  · intro h
    have h' := walk_floor hg h
    have hn : 800-d ≤ 400 := (le_csSup (floors_bdd _) h').trans_eq hp
    rcases (show 400 ≤ d by linarith).eq_or_lt with h'|h'
    · subst d;exact Or.inr ⟨rfl,he.2.mp h⟩
    exact Or.inl h'
  rintro (h|⟨rfl,h⟩)
  · obtain ⟨d',hd,X,Y,hw,hb,_⟩ := Down.almost hg (by linarith : 800 - bestPass g < d)
    exact ⟨X,Y,hw,fun n τ hm h0 h1 => (hb n τ hm h0 h1).trans hd.le⟩
  exact he.2.mpr h

theorem full (u : ℝ) : alternatives (raw u) u :=
  complete (valid u) (no_gap u) (same_pass u) (equality u)

end Water.Last
