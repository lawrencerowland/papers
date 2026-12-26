import Detours.Free

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {K : Set Plane} {p q o : Plane} {d r : ℝ}

def reverse (T : Trip K p q d) : Trip K q p d where
  go t := T.go (d-t)
  nonneg := T.nonneg
  start := by rw [sub_zero,T.stop]
  stop := by rw [sub_self,T.start]
  inside _ := T.inside _
  speed s t h := by
    rw [span_symm]
    exact (T.speed _ _ (sub_le_sub_left h _)).trans_eq (by ring)

def mirror (T : Trip (Prod.swap ⁻¹' K) p.swap q.swap d) : Trip K p q d where
  go t := (T.go t).swap
  nonneg := T.nonneg
  start := by rw [T.start];rfl
  stop := by rw [T.stop];rfl
  inside t := T.inside t
  speed s t h := (both _ _).trans_le (T.speed _ _ h)

theorem horizontal (h : ∀ x ∈ uIcc p.1 q.1, (x,p.2) ∈ K) (he : p.2 = q.2) :
    Nonempty (Trip K p q |p.1-q.1|) :=
  ⟨mirror (straight (p:=p.swap) (q:=q.swap) (K:=Prod.swap ⁻¹' K) h he).some⟩

theorem side {x y : ℝ} (h : |x-y| ≤ r) {t : ℝ} (ht : t ∈ uIcc x (y+r)) :
    |t-y| ≤ r := by
  rw [abs_le] at h ⊢
  have hh : t ∈ Icc (y-r) (y+r) :=
    uIcc_subset_Icc (by constructor <;> linarith : x ∈ Icc (y-r) (y+r))
      (by constructor <;> linarith : y+r ∈ Icc (y-r) (y+r)) ht
  constructor <;> linarith [hh.1,hh.2]

theorem span_side {x y : ℝ} (h : |x-y| ≤ r) : |x-(y+r)| ≤ 2*r := by
  rw [abs_le] at h ⊢
  constructor <;> linarith

def corner (o : Plane) (r : ℝ) : Plane := (o.1+r,o.2+r)

theorem go_corner (hr : 0 < r) (hp : p ∈ sphere o r) :
    Nonempty (Trip (sphere o r) p (corner o r) (4*r)) := by
  rw [mem_sphere,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_eq_iff] at hp
  rcases hp with ⟨ha,hb⟩|⟨hb,ha⟩
  · rw [ha] at hb
    let b : Plane := (p.1,o.2+r)
    have h₁ : Nonempty (Trip (sphere o r) p b |p.2-(o.2+r)|) := by
      refine straight (he:=rfl) ?_
      intro y hy
      simp only [mem_sphere,Prod.dist_eq,Real.dist_eq,ha]
      exact max_eq_left (side hb hy)
    have h₂ : Nonempty (Trip (sphere o r) b (corner o r) |p.1-(o.1+r)|) := by
      refine horizontal (he:=rfl) ?_
      intro x hx
      simp only [mem_sphere,Prod.dist_eq,Real.dist_eq,b,add_sub_cancel_left,abs_of_pos hr]
      exact max_eq_right (side ha.le hx)
    exact Water.Detour.slow (h₁.some.join h₂.some) (by linarith [span_side hb,span_side ha.le])
  rw [hb] at ha
  let b : Plane := (o.1+r,p.2)
  have h₁ : Nonempty (Trip (sphere o r) p b |p.1-(o.1+r)|) := by
    refine horizontal (he:=rfl) ?_
    intro x hx
    simp only [mem_sphere,Prod.dist_eq,Real.dist_eq,hb]
    exact max_eq_right (side ha hx)
  have h₂ : Nonempty (Trip (sphere o r) b (corner o r) |p.2-(o.2+r)|) := by
    refine straight (he:=rfl) ?_
    intro y hy
    simp only [mem_sphere,Prod.dist_eq,Real.dist_eq,b,add_sub_cancel_left,abs_of_pos hr]
    exact max_eq_left (side hb.le hy)
  exact Water.Detour.slow (h₁.some.join h₂.some) (by linarith [span_side hb.le,span_side ha])

theorem perimeter (hr : 0 < r) (hp : p ∈ sphere o r) (hq : q ∈ sphere o r) :
    Nonempty (Trip (sphere o r) p q (8*r)) := by
  rw [show 8*r = 4*r+4*r by ring]
  exact ⟨(go_corner hr hp).some.join (reverse (go_corner hr hq).some)⟩

end Jump
end Detours
