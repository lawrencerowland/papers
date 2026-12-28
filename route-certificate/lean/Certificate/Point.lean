import Certificate.Slide
import Water.Jets

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate.Sample

variable {ε δ x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


local notation "S" => Real.smoothTransition

open Water.Movie

variable {m : ℕ} {ρ R : ℝ}

theorem match_close (n m : ℕ) (ha : a ∈ Ioo (0:ℝ) 0.05) (hρ : 0 < ρ) :
    ∃ δ ε, Small a δ ε ∧
    near m ρ (mapHill n a δ ε) (terrain n 0) ∧
    ∀ N, Drift N (terrain n 0) (mapHill n a δ ε) ρ := by
  have h : 0 < ρ/2 := by positivity
  obtain ⟨b,hb,hu⟩ := from_smooth (G:=shiftOnly n a) (joint_shift n a) (m+1) h
  obtain ⟨δ,hδ,h'⟩ := exists_between (lt_min ha.1 hb)
  obtain ⟨ha',hb'⟩ := lt_min_iff.mp h'
  have h₁ := hu δ ⟨hδ,hb'⟩
  rw [unchanged] at h₁
  obtain ⟨c,hc,hv⟩ := from_smooth (G:=mapHill n a δ) (joint_lift n a δ) (m+1) h
  obtain ⟨ε,he,hs⟩ := can_lower hδ ha' ha.2 hc
  have h₂ := hv ε ⟨hs.lower,he⟩
  rw [on_zero] at h₂
  have heq : near (m+1) ρ (mapHill n a δ ε) (terrain n 0) := by
    intro p hp
    obtain ⟨h3,h4⟩ := h₁ p hp
    obtain ⟨h5,h6⟩ := h₂ p hp
    constructor
    · exact (abs_sub_le _ (shiftOnly n a δ p) _).trans_lt (by linarith)
    intro j hj
    exact (dist_triangle _ (iteratedFDeriv ℝ j (shiftOnly n a δ) p) _).trans_lt
      (by linarith [h4 j hj,h6 j hj])
  refine ⟨δ,ε,hs,fun p hp => ⟨(heq p hp).1,fun j hj => (heq p hp).2 j (by omega)⟩,?_⟩
  exact drift_of_jets (smooth_terrain n (by norm_num : (0:ℝ) ∈ Icc 0 1))
    (map_properties hs n).1 hρ (fun p hp => (heq p hp).2 1 (by omega))

/-- The reference terrain is fixed before the sampling sites, error
tolerance and derivative order. The alternative agrees at every site in
height and every derivative. Both have a 400 m walk, with the same pass.
The climb constraint is exact. -/
theorem point_limit (hr : 1 < R) :
    ∃ f, Admissible f ∧ bestPass f = 400 ∧
      (∀ N, (∃ d, fitsR N f d 400) ∧ shortestR N f 412 (2*N.diag)) ∧
      ∀ A : Set Plane, A.Finite → ∀ m : ℕ, ∀ ρ > 0,
        ∃ g, Admissible g ∧ bestPass g = 400 ∧
          (∀ p ∈ A, g p = f p ∧ ∀ j, iteratedFDeriv ℝ j g p = iteratedFDeriv ℝ j f p) ∧
          near m ρ g f ∧
          ∀ N, Drift N f g ρ ∧ (∃ d, fitsR N g d 400) ∧
            (∃ e, shortestR N g 412 e ∧ R*(2*N.diag) < e) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (6*R)
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have h0 : (0:ℝ) ∈ Icc 0 1 := by norm_num
  refine ⟨terrain n 0,smooth_terrain n h0,terrain_pass n h0,
    fun N => ⟨Gate.through N n h0,straight N n le_rfl⟩,?_⟩
  intro A hA m ρ hρ
  obtain ⟨a,ha,he⟩ := avoid_finite n hA
  obtain ⟨δ,ε,hs,hclose,hd⟩ := match_close n m ha hρ
  obtain ⟨hg,hpass,hwalk⟩ := map_properties hs n
  refine ⟨_,hg,hpass,fun p hp => ⟨agree hs (he p hp),same_jet hs (he p hp)⟩,
    hclose,fun N => ⟨hd N,hwalk N,?_⟩⟩
  obtain ⟨v,hv⟩ := hwalk N
  obtain ⟨e,he'⟩ := attained hg.smooth.continuous
    (wait_until hv le_rfl (by norm_num : (400:ℝ) ≤ 412))
  exact ⟨e,he',by linarith [necessary hn' hs he'.1,
    mul_le_mul_of_nonneg_left N.diag_range.2 (by linarith : 0 ≤ R)]⟩

end Route.Gate.Sample
