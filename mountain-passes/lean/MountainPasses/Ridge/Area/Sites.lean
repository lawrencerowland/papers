import MountainPasses.Ridge.Area.Twist

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge.Relocation

def reachable (s : Set ℂ) (x y : ℂ) : Prop :=
  ∃ f : Relocation, f.e x = y ∧ ∀ z ∈ s, f.e z = z

theorem near_move (s : Set ℂ) (hs : s.Finite) {x : ℂ} (hx : x ∈ inside \ s) :
    ∀ᶠ y in 𝓝 x, reachable s x y := by
  obtain ⟨d,hd,hsep⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl x hx.2
  have hx' : ‖x‖ < 1 := by simpa [inside] using hx.1
  let r := min d (1-‖x‖)/4
  have hr : 0 < r := div_pos (lt_min hd (sub_pos.mpr hx')) (by norm_num)
  have h1 : 4*r ≤ d := by unfold r;linarith [min_le_left d (1-‖x‖)]
  have h2 : 4*r ≤ 1-‖x‖ := by unfold r;linarith [min_le_right d (1-‖x‖)]
  filter_upwards [ball_mem_nhds x hr] with y hy
  let a := (x+y)/2
  have ha : ‖a-x‖ < r/2 := by
    rw [show a-x = (y-x)/2 by unfold a;ring, norm_div,Complex.norm_ofNat]
    exact div_lt_div_of_pos_right (show ‖y-x‖ < r by rwa [← dist_eq_norm]) (by norm_num)
  let φ := fun t : ℝ => π * smoothTransition ((r^2-t)/(r^2/2))
  have hφ : ContDiff ℝ ∞ φ := by
    have ht : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    unfold φ
    fun_prop
  have hzero (z : ℂ) (hz : r ≤ ‖z-a‖) : φ (‖z-a‖^2) = 0 := by
    unfold φ
    rw [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)),mul_zero]
  have hb : ‖a‖+r < 1 := by linarith [norm_sub_norm_le a x]
  refine ⟨twist a hφ hb hzero,?_,?_⟩
  · have he : φ (‖x-a‖^2) = π := by
      rw [norm_sub_rev]
      unfold φ
      rw [smoothTransition.one_of_one_le ((one_le_div (by positivity : 0 < r^2/2)).mpr
        (by nlinarith [norm_nonneg (a-x)])),mul_one]
    change spin a φ x = y
    rw [spin,he,Complex.exp_pi_mul_I]
    unfold a
    ring
  · intro z hz
    have ht : d ≤ ‖z-x‖ := by
      rw [← dist_eq_norm,← not_lt]
      exact fun h => hsep (mem_ball.mpr h) hz
    have hh : r ≤ ‖z-a‖ := by linarith [norm_sub_le_norm_sub_add_norm_sub z a x]
    change spin a φ z = z
    rw [spin,hzero z hh,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
    abel

theorem punctured {s : Set ℂ} (hs : s.Finite) : IsPreconnected (inside \ s) := by
  let f : ℂ → ℂ := fun z => (Homeomorph.unitBall z : ℂ)
  have hf : Continuous f := continuous_subtype_val.comp Homeomorph.unitBall.continuous
  have hi : Function.Injective f := Subtype.val_injective.comp Homeomorph.unitBall.injective
  have he : f '' (f ⁻¹' s)ᶜ = inside \ s := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(Homeomorph.unitBall y).property,hy⟩
    intro hz
    obtain ⟨y,hy⟩ := Homeomorph.unitBall.surjective (⟨z,hz.1⟩ : inside)
    have he : f y = z := congrArg Subtype.val hy
    exact ⟨y, fun ht => hz.2 (he ▸ (show f y ∈ s from ht)),he⟩
  rw [← he]
  exact ((hs.preimage hi.injOn).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected.image _ hf.continuousOn

theorem move {s : Set ℂ} (hs : s.Finite) {x y : ℂ} (hx : x ∈ inside \ s)
    (hy : y ∈ inside \ s) : reachable s x y := by
  refine (punctured hs).induction₂ (reachable s)
    (fun _ ha => (near_move s hs ha).filter_mono nhdsWithin_le_nhds) ?_ ?_ hx hy
  · rintro a b c _ _ _ ⟨f,hab,hf⟩ ⟨g,hbc,hg⟩
    exact ⟨f.trans g, (congrArg g.e hab).trans hbc, fun z hz =>
      (congrArg g.e (hf z hz)).trans (hg z hz)⟩
  · rintro a b _ _ ⟨f,rfl,hf⟩
    exact ⟨f.symm,f.e.symm_apply_apply _,fun z hz =>
      f.e.injective ((f.e.apply_symm_apply z).trans (hf z hz).symm)⟩

theorem finite_sites {ι : Type} (t : Finset ι) (x y : ι → ℂ)
    (hx : ∀ i, x i ∈ inside) (hy : ∀ i, y i ∈ inside)
    (ix : Function.Injective x) (iy : Function.Injective y) :
    ∃ f : Relocation, ∀ i ∈ t, f.e (x i) = y i := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨refl,by simp⟩
  | @insert i t hit ih =>
    obtain ⟨f,hf⟩ := ih
    let s := y '' (↑t : Set ι)
    have hi : f.e (x i) ∈ inside \ s := by
      refine ⟨(f.preserves _).mpr (hx i),?_⟩
      rintro ⟨j,hj,he⟩
      exact hit ((ix (f.e.injective ((hf j hj).trans he))) ▸ hj)
    have hj : y i ∈ inside \ s := by
      refine ⟨hy i,?_⟩
      rintro ⟨j,hj,he⟩
      exact hit (iy he ▸ hj)
    obtain ⟨g,hg,hs⟩ := move (t.finite_toSet.image y) hi hj
    refine ⟨f.trans g,?_⟩
    intro j h
    rcases Finset.mem_insert.mp h with h|h
    · subst j
      exact hg
    exact (congrArg g.e (hf j h)).trans (hs _ ⟨j,h,rfl⟩)

end MountainPasses.Ridge.Relocation
