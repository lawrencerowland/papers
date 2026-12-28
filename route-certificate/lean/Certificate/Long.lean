import Certificate.Marks

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate

variable {ε x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


theorem approach_bound {p : ℝ → Plane} {z : ℝ} (hn : 0 < n)
    (hp : Continuous p) (pace : ∀ s t : ℝ, s ≤ t → |(p s).1-(p t).1| ≤ t-s)
    (hz : |z| = 1) (h0 : 0.4 ≤ radius (p 0)) (hd : 0 ≤ d)
    (side0 : z*crossY n (p 0) < 0) (atend : crossY n (p d) = 0)
    (gate : ∀ s ∈ Icc (0:ℝ) d, crossY n (p s) = 0 → radius (p s) < 0.05)
    (first : ∀ s ∈ Icc (0:ℝ) d, radius (p s) < 0.4 → (p s).2 = 0 → a ≤ s) :
    a+0.8*n-0.25 ≤ d := by
  have hend := gate d ⟨hd,le_rfl⟩ atend
  obtain ⟨t,ht,he,hout⟩ := entry hp hd h0 (by linarith)
  have hside (u) (hu : u ∈ Icc (0:ℝ) t) : z*crossY n (p u) < 0 := by
    by_contra! h
    have hc : Continuous (fun s => z*crossY n (p s)) :=
      continuous_const.mul ((cross_cont n).comp hp)
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hu.1 hc.continuousOn
      (show (0:ℝ) ∈ Icc (z*crossY n (p 0)) (z*crossY n (p u)) from ⟨side0.le,h⟩)
    have hzero : crossY n (p s) = 0 := (mul_eq_zero.mp hs').resolve_left
      (fun h => by rw [h,abs_zero] at hz;norm_num at hz)
    linarith [gate s ⟨hs.1,hs.2.trans (hu.2.trans ht.2)⟩ hzero,
      hout s ⟨hs.1,hs.2.trans hu.2⟩]
  obtain ⟨s,hs,hg,hl⟩ := count_marks hp pace hz h0 he ht.1 hout hside
    (fun s h => first s ⟨h.1,h.2.trans ht.2⟩) (2*n-1) (by omega)
  have hrad := (mark_coords hz hg).1
  have hbound := abs_sub_le (p s).1 (p d).1 1.5
  rw [hrad] at hbound
  have eq : (((2*n-1:ℕ):ℝ)) = 2*n-1 := by
    rw [Nat.cast_sub (by omega)];push_cast;rfl
  rw [eq] at hl
  linarith [pace s d (hs.2.trans ht.2),(radial (p d)).1,hout s hs]

/-- A cheap walk must traverse the annulus from *both* sides. This is a
bound on every journey, independent of any rule for choosing the route. -/
theorem long (hn : 0 < n) (he : ε ∈ Icc (0:ℝ) 1)
    (hb : b < 412+ε) (hf : fitsR N (terrain n ε) d b) :
    1.6*n+2.6 ≤ d := by
  obtain ⟨T,hT⟩ := hf
  obtain ⟨t,ht,hy⟩ := crossing_time T n
  have gate (s) (hs : s ∈ Icc (0:ℝ) d) := squeezed he (all_above he hb hT hs)
  have hx (s t) (h : s ≤ t) :
      |(T.go s).1-(T.go t).1| ≤ t-s := (N.horiz _ _).trans (T.speed _ _ h)
  have inb : 2.1+0.8*n-0.25 ≤ t := by
    refine approach_bound (z:=1) hn (continuous_journey T) hx abs_one ?_ ht.1
      ?_ hy (fun s h => gate s ⟨h.1,h.2.trans ht.2⟩) ?_
    · rw [T.start]
      exact inside_box.left
    · rw [T.start,crossY]
      norm_num [P,(wind n).left]
    intro s hs hr _
    have ha := hx 0 s hs.1
    rw [T.start,sub_zero] at ha
    change |(-1:ℝ)-(T.go s).1| ≤ s at ha
    linarith [(abs_le.mp ha).1,(abs_lt.mp ((radial _).1.trans_lt hr)).1]
  have outb : 1+0.8*n-0.25 ≤ d-t := by
    let p := fun s => T.go (d-s)
    have hp : Continuous p := (continuous_journey T).comp (continuous_const.sub continuous_id)
    have hp0 : p 0 = Q := by simp only [p,sub_zero,T.stop]
    have hpd : p (d-t) = T.go t := by simp only [p,sub_sub_cancel]
    refine approach_bound (z:=-1) hn hp ?_ (by norm_num) ?_ (by linarith [ht.2]) ?_ ?_ ?_ ?_
    · intro u v huv
      unfold p
      rw [abs_sub_comm]
      exact (hx _ _ (sub_le_sub_left huv d)).trans_eq (by ring)
    · rw [hp0]
      exact inside_box.right
    · rw [hp0,crossY]
      norm_num [Q,(wind n).right]
    · rwa [hpd]
    · intro s hs
      exact gate (d-s) ⟨by linarith [hs.2,ht.1],by linarith [hs.1]⟩
    intro s hs _ hy'
    have ha : |(p s).2-(T.go d).2| ≤ d-(d-s) :=
      (N.vert _ _).trans (T.speed _ _ (by linarith [hs.1] : d-s ≤ d))
    rw [T.stop,hy',sub_sub_cancel] at ha
    norm_num [Q] at ha
    exact ha
  linarith

end Route.Gate
