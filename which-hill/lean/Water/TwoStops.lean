import Water.RouteRows

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! Two stops on the same walk. The first one depends on the known
route and an inner strip. The second can also use the first height. -/

variable {s : ℝ} {X Y : ℝ → ℝ}

theorem two_positions (hw : Walk X Y) (hd : 0 < d) :
    ∃ r ∈ times, ∀ z : ℝ, ∃ q ∈ times, ∀ t s : ℝ, d < t → d < s →
      400 ≤ z → film t (X r,Y r) = z → film s (X r,Y r) = z →
      400 ≤ film t (X q,Y q) → film t (X q,Y q) = film s (X q,Y q) →
      Compass.index t = Compass.index s := by
  obtain ⟨T,P,c,hl,hp⟩ := visits hw
  obtain ⟨k,hk,hm,hf⟩ := useful_row (max 128 d⁻¹)
  obtain ⟨hr,hp'⟩ := hp k hm
  refine ⟨T k,hr,fun z => ?_⟩
  let U := shortlist d (X (T k),Y (T k)) z
  have hs : U.Finite := shortlist_finite hd hk hp' z hf
  have hi : U ⊆ Icc (97:ℝ) 100 := by
    rintro _ ⟨t,_,rfl,_⟩;exact index_range t
  obtain ⟨j,hj,_,ha⟩ := second_row hs hi hl (max 128 d⁻¹)
  obtain ⟨hw',hv⟩ := hp j ((max_lt_iff.mp hj).1.le)
  refine ⟨T j,hw',?_⟩
  intro t s ht hs hz ht' hs' hy he
  have hu : Compass.index t ∈ U := ⟨t,ht,rfl,hz.trans_eq ht'.symm,ht'⟩
  have hv' : Compass.index s ∈ U := ⟨s,hs,rfl,hz.trans_eq hs'.symm,hs'⟩
  rcases lt_trichotomy (Compass.index t) (Compass.index s) with h|h|h
  · obtain ⟨h₁,h₂⟩ := ha _ hu _ hv' h
    exact (h₂ (same_reading hd hj hv ht hs hy he h₁)).elim
  · exact h
  obtain ⟨h₁,h₂⟩ := ha _ hv' _ hu h
  exact (h₂ (same_reading hd hj hv hs ht (hy.trans_eq he) he.symm h₁)).elim

def explain (X Y : ℝ → ℝ) (d r q z w : ℝ) : ℝ := by
  classical
  exact if h : ∃ t > d, film t (X r,Y r) = z ∧ film t (X q,Y q) = w
    then Compass.index h.choose else 99

/-- The only data from the walk used by the decoder, besides its
known positions, are the two heights. The second stop may lie earlier
on the route than the first. No regularity of the decoder is asserted. -/
theorem decide_at_two (hw : Walk X Y) (hd : 0 < d) :
    ∃ r ∈ times, ∃ q : ℝ → ℝ, (∀ z, q z ∈ times) ∧
    ∃ read : ℝ → ℝ → ℝ, ∀ t : ℝ, d < t →
      let z := film t (X r,Y r)
      let w := film t (X (q z),Y (q z))
      400 ≤ z → 400 ≤ w → read z w = Compass.index t := by
  obtain ⟨r,hr,h⟩ := two_positions hw hd
  choose q hq he using h
  refine ⟨r,hr,q,hq,fun z w => explain X Y d r (q z) z w,?_⟩
  intro t ht z w hz hw'
  change explain X Y d r (q z) z w = Compass.index t
  unfold explain
  split
  next ha =>
    obtain ⟨hs,hs',hs''⟩ := ha.choose_spec
    exact (he z t _ ht hs hz rfl hs' hw' hs''.symm).symm
  next ha => exact (ha ⟨t,ht,rfl,rfl⟩).elim


/-- Once a discrepancy with the opening hill has been found, use just
its location and the known route to choose the first of two stops.
The route need only be dry at the two stops. In particular any
successful dry crossing meets this condition. -/
theorem two_stops (hw : Walk X Y) (p : Plane) :
    ∃ r ∈ times, ∃ q : ℝ → ℝ, (∀ z, q z ∈ times) ∧
    ∃ read : ℝ → ℝ → ℝ, ∀ t : ℝ, film t p ≠ reference p →
      let z := film t (X r,Y r)
      let w := film t (X (q z),Y (q z))
      400 ≤ z → 400 ≤ w → read z w = Compass.index t ∧
        ∀ C F D J : Prop, answers (film t) C F D J ↔ answers (landscape (read z w)) C F D J := by
  by_cases hp : 0 < p.1
  · obtain ⟨r,hr,q,hq,read,he⟩ := decide_at_two hw (half_pos hp)
    refine ⟨r,hr,q,hq,read,?_⟩
    intro t ht z w hz hw'
    have hx : read z w = Compass.index t := he t (changed ht).2 hz hw'
    refine ⟨hx,fun C F D J => ?_⟩
    rw [hx,classification]
  have h₀ : (0:ℝ) ∈ times := by norm_num [times]
  exact ⟨0,h₀,fun _ => 0,fun _ => h₀,fun _ _ => 99,fun _ h => (hp (changed h).1).elim⟩

end Water.Track
