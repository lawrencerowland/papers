import Water.Polygon

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff
namespace Water.Precision
open Paired Paired.Sard Paired.Layout
open Spiral Wrap
open Trade

/-! Each of the m equally spaced directions pairs up all vertices.
The directions are not chosen adaptively. -/

def mirror (m l j : ℕ) := if j ≤ l then l-j else 2*m+l-j
def bearing (m l : ℕ) := -cos (angle m l)/sin (angle m l)
def bearings (m : ℕ) := (Finset.range m).image fun i => bearing m (2*i+1)

variable {m l i j : ℕ}

theorem mirror_bounds (hl : l < 2*m) (hj : j < 2*m) : mirror m l j < 2*m := by
  unfold mirror;split <;> omega

theorem mirror_twice (hj : j < 2*m) : mirror m l (mirror m l j) = j := by
  unfold mirror
  split_ifs <;> omega

theorem mirror_swap (ho : Odd l) (hj : j < 2*m) : evenSide (mirror m l j) = !evenSide j := by
  obtain ⟨k,hk⟩ := ho.exists_bit1
  unfold mirror
  split
  · by_cases he : j % 2 = 0
    · have h1 : (l-j)%2 ≠ 0 := by omega
      simp [evenSide,h1,he]
    have h1 : (l-j)%2 = 0 := by omega
    simp [evenSide,h1,he]
  by_cases he : j % 2 = 0
  · have h1 : (2*m+l-j)%2 ≠ 0 := by omega
    simp [evenSide,h1,he]
  have h1 : (2*m+l-j)%2 = 0 := by omega
  simp [evenSide,h1,he]

theorem angle_mirror (hj : j < 2*m) :
    angle m (mirror m l j)+angle m j = angle m l ∨
    angle m (mirror m l j)+angle m j = angle m l+π := by
  have hm : 0 < m := by omega
  unfold mirror
  split
  next h =>
    left;unfold angle;rw [Nat.cast_sub h];ring
  right
  unfold angle;rw [Nat.cast_sub (by omega : j ≤ 2*m+l)]
  push_cast
  field_simp;ring

theorem cis_pi' (x : ℝ) : cis (x+π) = -cis x := by
  apply Complex.ext
  · rw [cis_re,cos_add_pi,Complex.neg_re,cis_re]
  rw [cis_im,sin_add_pi,Complex.neg_im,cis_im]

theorem mirror_line (hj : j < 2*m) (l : ℕ) :
    ∃ t : ℝ, vertex m (mirror m l j) = vertex m j +
      (t:ℂ)*(cis (3*π/4)*cis (angle m l)) := by
  simp_rw [← sub_eq_iff_eq_add',chord_diff,← cis_add]
  rcases angle_mirror (l := l) hj with h|h
  · rw [h];exact ⟨_,rfl⟩
  rw [h,← add_assoc,cis_pi',mul_neg]
  exact ⟨-(sin (angle m (mirror m l j)-angle m j)/125),by rw [Complex.ofReal_neg,neg_mul]⟩

theorem polygon_match (hm : Odd m) (hl : l < 2*m) (ho : Odd l) :
    Matches (polygon hm).A (polygon hm).colour (cis (polygon hm).θ*cis (angle m l)) := by
  let f := fun z => vertex m (mirror m l (index m z))
  have he {i : ℕ} (hi : i < 2*m) : f (vertex m i) = vertex m (mirror m l i) := by
    simp only [f,index_vertex hi]
  change Matches (corners m) (colour m) (cis (3*π/4)*cis (angle m l))
  refine ⟨f,?_⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  have ht := Finset.mem_range.mp hj
  have hu := mirror_bounds hl ht
  rw [he ht,he hu,mirror_twice ht]
  refine ⟨corner hu,rfl,?_,mirror_line ht l⟩
  rw [colour,colour,index_vertex hu,index_vertex ht,mirror_swap ho ht]

theorem bearing_odd {i : ℕ} (hi : i < m) : 2*i+1 < 2*m := by omega

theorem match_direction (hm : Odd m) (hi : i < m) :
    Matches (polygon hm).A (polygon hm).colour
      (cis (polygon hm).θ * direction (bearing m (2*i+1))) := by
  let l := 2*i+1
  have hp : 0 < sin (angle m l) :=
    sin_pos_of_pos_of_lt_pi (angle_positive (odd_pos hm) (Nat.succ_pos _)) (angle_bounds (bearing_odd hi))
  have he : cis (angle m l) = (sin (angle m l):ℂ) * direction (bearing m l) := by
    apply Complex.ext
    · rw [cis_re,Complex.re_ofReal_mul]
      change cos (angle m l) = sin (angle m l)* -(-cos (angle m l)/sin (angle m l))
      field_simp
    rw [cis_im,Complex.im_ofReal_mul]
    change sin (angle m l) = sin (angle m l)*1
    ring
  obtain ⟨σ,hσ⟩ := polygon_match hm (bearing_odd hi) (show Odd l from ⟨i,rfl⟩)
  refine ⟨σ,?_⟩
  intro z hz
  obtain ⟨hv,hj,hc,t,ht⟩ := hσ z hz
  refine ⟨hv,hj,hc,t*sin (angle m l),?_⟩
  change σ z = z + (t:ℂ)*(cis (polygon hm).θ*cis (angle m l)) at ht
  rw [ht,he,Complex.ofReal_mul];ring

theorem vertical_match (hm : Odd m) : Matches (polygon hm).A (polygon hm).colour
    (cis (polygon hm).θ * Complex.I) := by
  have he : cis (angle m m) = Complex.I := by
    rw [angle_m (odd_pos hm),cis_quarter]
  rw [← he]
  exact polygon_match hm (by have := odd_pos hm;omega) hm

theorem bearing_ne (hi : 0 < i) (hl : i < j) (hj : j < 2*m) :
    bearing m i ≠ bearing m j := by
  have hm : 0 < m := by omega
  have h1 := angle_positive hm hi
  have h2 := angle_bounds (show i < 2*m by omega)
  have h3 := angle_positive hm (hi.trans hl)
  have h4 := angle_bounds hj
  have h5 : angle m i < angle m j := by
    have ha : (i:ℝ) < j := by exact_mod_cast hl
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ha pi_pos) (by positivity)
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h5)
    (show angle m j-angle m i < π by linarith)
  intro he
  unfold bearing at he
  rw [div_eq_div_iff (sin_pos_of_pos_of_lt_pi h1 h2).ne'
    (sin_pos_of_pos_of_lt_pi h3 h4).ne'] at he
  rw [sin_sub] at hs
  linarith

theorem bearings_card (m : ℕ) : (bearings m).card = m := by
  unfold bearings
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rcases lt_trichotomy i j with h|h|h
  · exact (bearing_ne (Nat.succ_pos _) (by omega : 2*i+1 < 2*j+1) (bearing_odd hj') he).elim
  · exact h
  exact (bearing_ne (Nat.succ_pos _) (by omega : 2*j+1 < 2*i+1) (bearing_odd hi') he.symm).elim

end Water.Precision
