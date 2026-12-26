import Water.Still

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Compass
open Paired Paired.Sard

open Last SixCases LocalView Movie

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


open Wrap Spiral

/-! Four fixed height readings locate the crest, including a
crest exactly at the end of its allowed range. -/

def marks : Finset ℝ := {-1/8,-1/16,0,1/16}

theorem mark_bounds (hy : y ∈ marks) : |y| ≤ 1/8 := by
  simp only [marks,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl|rfl|rfl|rfl <;> norm_num

theorem before (ha : -1/8 ≤ a) (hb : a < 1/8) :
    ∃ y ∈ marks, y ≤ a ∧ a < y+1/16 := by
  rcases lt_or_ge a (-1/16) with h|h
  · exact ⟨-1/8,by simp [marks],ha,by linarith⟩
  rcases lt_or_ge a 0 with h'|h'
  · exact ⟨-1/16,by simp [marks],h,by linarith⟩
  rcases lt_or_ge a (1/16) with h''|h''
  · exact ⟨0,by simp [marks],h',by linarith⟩
  exact ⟨1/16,by simp [marks],h'',by linarith⟩

theorem mark_strict (ha : -1/8 ≤ a) (hb : b ≤ 1/8) (he : a < b) :
    ∃ y ∈ marks, bump (y-b) < bump (y-a) := by
  obtain ⟨y,hy,h₁,h₂⟩ := before ha (he.trans_le hb)
  refine ⟨y,hy,?_⟩
  have hp : 0 < 1-256*(y-a)^2 := by nlinarith
  have hh : 1-256*(y-b)^2 < 1-256*(y-a)^2 := by nlinarith
  unfold bump
  rcases le_or_gt (1-256*(y-b)^2) 0 with hn|hn
  · rw [smoothTransition.zero_of_nonpos hn];exact smoothTransition.pos_of_pos hp
  exact step_strict ⟨hn.le,by nlinarith⟩ ⟨hp.le,by nlinarith⟩ hh

theorem identified (ha : |a| ≤ 1/8) (hb : |b| ≤ 1/8)
    (he : ∀ y ∈ marks, bump (y-a) = bump (y-b)) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨y,hy,hh⟩ := mark_strict (a := a) (by linarith [(abs_le.mp ha).1]) (abs_le.mp hb).2 h
    exact False.elim (hh.ne (he _ hy).symm)
  · exact h
  obtain ⟨y,hy,hh⟩ := mark_strict (a := b) (by linarith [(abs_le.mp hb).1]) (abs_le.mp ha).2 h
  exact False.elim (hh.ne (he _ hy))

def location (u x : ℝ) := if u ≤ 99 then RootRidge.centre u x else Thread.centre u x

theorem early (hu : u ≤ 99) (x : ℝ) : location u x = RootRidge.centre u x := if_pos hu

theorem late (hu : 99 ≤ u) (x : ℝ) : location u x = Thread.centre u x := by
  rcases hu.eq_or_lt with rfl|h
  · rw [early le_rfl]
    simp [RootRidge.centre,Thread.centre,RootRidge.wave,Thread.wave,RootRidge.gain,
      Thread.gain,sub_self,smoothTransition.zero_of_nonpos le_rfl]
  exact if_neg h.not_ge

theorem format (u : ℝ) :
    ∃ A : RowLaw, landscape u = A.terrain ∧ location u = A.centre := by
  rcases le_total u 99 with h|h
  · exact ⟨RootRidge.rule u,left h,funext (early h)⟩
  exact ⟨Thread.rule u,right h,funext (late h)⟩

theorem loc_bound (u : ℝ) (hx : x ≤ 1/128) : |location u x| ≤ 1/8 := by
  obtain ⟨A,_,h⟩ := format u
  rw [h];exact small A (by linarith)

theorem height_at (u : ℝ) (hx : x ∈ Ioc (0:ℝ) (1/128)) (hy : y ∈ marks) :
    landscape u (x,y) = foot x + extra x * bump (y-location u x) := by
  have hm := mark_bounds hy
  let z : ℂ := ⟨x,y⟩
  have hh : ‖z‖ < 1/4 := by
    have hn : ‖z‖^2 = x^2+y^2 := Hills.norm_formula z
    nlinarith [sq_abs y,abs_nonneg y,hx.1,hx.2]
  obtain ⟨A,ha,he⟩ := format u
  rw [ha,he,A.fibre]
  change profile3D (Last.hill (A.setting x)) z = _
  rw [small_transfer _ hh]
  change raw (A.setting x) (y,x) = _
  rw [right_side _ _ hx.1.le,taper_full (by linarith : |y| ≤ 8/5),one_mul,A.row]

theorem get_location (hx : x ∈ Ioc (0:ℝ) (1/128))
    (h : ∀ y ∈ marks, landscape u (x,y) = landscape v (x,y)) :
    location u x = location v x := by
  have he := extra_pos (show x ∈ Ioo (0:ℝ) 2 from ⟨hx.1,by linarith [hx.2]⟩)
  apply identified (loc_bound u hx.2) (loc_bound v hx.2)
  intro y hy
  have hh := h y hy
  rw [height_at u hx hy,height_at v hx hy] at hh
  exact mul_left_cancel₀ he.ne' (add_left_cancel hh)

end Water.Compass
