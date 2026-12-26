import Water.QuarterTurn

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! Exact decision using two heights at positions fixed together.
When both readings are inside the bump, invert its profile to
obtain the two unsigned sideways distances. -/

def reports (k H a : ℝ) : Prop :=
  |a| < 1/16 ∧ H = foot k⁻¹ + extra k⁻¹ * bump a

def passes (k H G : ℝ) : Prop :=
  ∃ a b : ℝ, reports k H a ∧ reports (k+spacing) G b ∧ (16*a)^2+(16*b)^2 ≤ 1

theorem tap_at (hk : 128 ≤ k) (u : ℝ) :
    tap k u = foot k⁻¹ + extra k⁻¹ * bump (location u k⁻¹) := by
  rw [tap,height_near _ hk (by norm_num),zero_sub,bump,bump,neg_sq]

theorem reports.square (hr : reports k (tap k u) a) (hk : 128 ≤ k) :
    (16*a)^2 = (unitShift k u)^2 := by
  have he : 0 < extra k⁻¹ := extra_pos
    ⟨inv_pos.mpr (by linarith),(inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by norm_num;linarith)⟩
  obtain ⟨ha,hb⟩ := hr
  rw [tap_at hk] at hb
  have hl := mul_left_cancel₀ he.ne' (add_left_cancel hb)
  have hx : |location u k⁻¹| < 1/16 := bump_in (by rw [hl]; exact (Echo.positive_bump ha).ne')
  have hi (x : ℝ) (h : |x| < 1/16) : 1-256*x^2 ∈ Icc (0:ℝ) 1 :=
    ⟨by nlinarith [sq_abs x,abs_nonneg x],by nlinarith⟩
  have hn := step_strict.injOn (hi _ hx) (hi _ ha) hl
  unfold unitShift
  linarith

theorem criterion (hk : Grid k) (hu : u ∈ Icc (97:ℝ) 100) :
    passes k (tap k u) (tap (k+spacing) u) ↔ u ≤ 199/2 := by
  have hb : 128 ≤ k := by linarith [hk.big]
  have hj : 128 ≤ k+spacing := by linarith [spacing_ok.1]
  constructor
  · rintro ⟨a,b,hr,hs,hh⟩
    rw [hr.square hb,hs.square hj] at hh
    exact le_of_not_gt fun h => (sum_high hk h hu.2).not_ge hh
  intro h
  refine ⟨_,_,⟨visible_on hk h (Or.inl rfl),tap_at hb u⟩,
    ⟨visible_on hk h (Or.inr (Or.inl rfl)),tap_at hj u⟩,?_⟩
  rcases h.eq_or_lt with rfl|h
  · exact (sum_edge hk).le
  exact (sum_low hk h).le

def locationOK (d k : ℝ) : Prop := k⁻¹ ∈ Ioo (0:ℝ) d ∧ (k⁻¹,0) ∈ frame

theorem grid_sites (hd : 0 < d) : ∃ k : ℝ, Grid k ∧ locationOK d k ∧
    locationOK d (k+spacing) ∧ locationOK d (k-spacing) := by
  obtain ⟨k,hk,hg⟩ := mark_grid (max 128 d⁻¹+1)
  refine ⟨k,hg,line_position hd (by linarith),line_position hd (by linarith [spacing_ok.1]),
    line_position hd (by linarith [spacing_ok.2])⟩

theorem measure (hx : locationOK d k) (hd : 0 < d) (ht : d < t) :
    film t (k⁻¹,0) = tap k (Compass.index t) :=
  Compass.full (p := (k⁻¹,0)) (hx.1.2.trans ht) (hd.trans ht)

theorem marked_pair (p : Plane) (hp : 0 < p.1) :
    ∃ k : ℝ, Grid k ∧ locationOK (p.1/2) k ∧ locationOK (p.1/2) (k+spacing) ∧
    ∀ t : ℝ, film t p ≠ reference p →
      (400 ∈ floors (film t) ↔ passes k (film t (k⁻¹,0)) (film t ((k+spacing)⁻¹,0))) := by
  have hd := half_pos hp
  obtain ⟨k,hk,h₁,h₂,_⟩ := grid_sites hd
  refine ⟨k,hk,h₁,h₂,fun t ht => ?_⟩
  rw [measure h₁ hd (changed ht).2,measure h₂ hd (changed ht).2,
    criterion hk (index_range t),(tells _).1]

end Water.Track
