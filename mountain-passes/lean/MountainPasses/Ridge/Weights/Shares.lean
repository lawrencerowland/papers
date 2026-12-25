import MountainPasses.Ridge.Model.Retime
import MountainPasses.Ridge.Weights.Samples

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {p : Fin n → ℝ}

variable {w : ℝ → ℝ} {t : ℝ} {m : Plan w b}
variable {u : Fin (n+1) → ℝ → ℝ}
open Knot

/-- Leaf densities. Smoothness is required only within the closed interval. -/
structure Shares (u : Fin (n+1) → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (u i) (Icc 0 1)
  pos : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 0 < u i t
  sum : ∀ t ∈ Icc (0:ℝ) 1, ∑ i, u i t = 1

theorem zone_sub : zone ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc start_pos.le le_rfl

theorem start_one : start ≤ 1 := by norm_num [start,base]

theorem uniform_small {α : Type} [Nonempty α] [Fintype α] {V : Type} [TopologicalSpace V]
    {K : Set V} (hc : IsCompact K) (hn : K.Nonempty)
    (f : α → V → ℝ) (hs : ∀ i, ContinuousOn (f i) K)
    (hp : ∀ i, ∀ t ∈ K, 0 < f i t) :
    ∃ d > 0, ∀ i, ∀ t ∈ K, d ≤ f i t := by
  classical
  choose z hz hmin using fun i => hc.exists_isMinOn hn (hs i)
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun j => f j (z j)) Finset.univ_nonempty
  exact ⟨_,hp i _ (hz i),fun j _ ht => (hi j (Finset.mem_univ _)).trans (hmin j ht)⟩

theorem small_ground (k : Supplies m) (hu : Shares u) :
    ∃ d > 0, ∀ i, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ zone, d*k.ground.den i t < π*u i s := by
  let f := fun i (st : ℝ × ℝ) => π*u i st.1 / (1+k.ground.den i st.2)
  have h (i : Fin (n+1)) (t : ℝ) : 0 < 1+k.ground.den i t :=
    add_pos_of_pos_of_nonneg one_pos (k.ground.den_nn _ _)
  obtain ⟨d,hd,he⟩ := uniform_small
    (isCompact_Icc.prod (show IsCompact zone from isCompact_Icc))
    ((nonempty_Icc.mpr zero_le_one).prod (nonempty_Icc.mpr start_one)) f
    (fun i => (continuousOn_const.mul ((hu.smooth i).continuousOn.comp
      continuous_fst.continuousOn (fun _ hst => hst.1))).div
        (continuous_const.add ((k.ground.den_sm i).continuous.comp continuous_snd)).continuousOn
          (fun st _ => (h i st.2).ne'))
    (fun i st hst => div_pos (mul_pos pi_pos (hu.pos i _ hst.1)) (h _ _))
  refine ⟨d,hd,fun i s hs t ht => ?_⟩
  have hh := (le_div_iff₀ (h i t)).mp (he i (s,t) ⟨hs,ht⟩)
  dsimp at hh
  nlinarith

theorem small_width (k : Supplies m) {d : ℝ} (hd : 0 < d) :
    ∃ a ∈ Ioc (0:ℝ) (1/8), ∀ z ∈ high m.F start, 4*a*base < d*k.ground.wt z := by
  obtain ⟨z,hz,hz'⟩ := (m.high_compact start_pos.le).exists_isMinOn
    ⟨_,m.peak_high start_one 0⟩ k.ground.smooth.continuous.continuousOn
  let c := d*k.ground.wt z
  have hc : 0 < c := mul_pos hd (k.positive z hz)
  refine ⟨min c (1/8),⟨lt_min hc (by norm_num),min_le_right _ _⟩,fun y hy => ?_⟩
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (hz' hy) hd.le)
  change 4 * min c (1/8) * base < c
  unfold base
  linarith [min_le_left c (1/8)]

/-- The two small constants are chosen once, independently of the new
merger heights. The first reserves a positive background everywhere.
The second controls the strip in the plane transport. -/
structure Recipe (m : Plan w b) (u : Fin (n+1) → ℝ → ℝ) extends Supplies m where
  frame : Frame b
  shares : Shares u
  d : ℝ
  dpos : 0 < d
  fits : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ zone, d*ground.den i t < π*u i s
  a : ℝ
  width : a ∈ Ioc (0:ℝ) (1/8)
  floor_lt : ∀ z ∈ high m.F start, 4*a*base < d*ground.wt z

theorem recipe (m : Plan w b) (hb : Frame b) (hu : Shares u) : Nonempty (Recipe m u) := by
  obtain ⟨k⟩ := supplies m
  obtain ⟨d,hd,he⟩ := small_ground k hu
  obtain ⟨a,ha,ha'⟩ := small_width k hd
  exact ⟨k,hb,hu,d,hd,he,a,ha,ha'⟩

def blend (t : ℝ) := smoothTransition ((t-start)/(stop-start))

theorem blend_sm : ContDiff ℝ ∞ blend :=
  smoothTransition.contDiff.comp (g := smoothTransition)
    (f := fun t => (t-start)/(stop-start)) (by fun_prop)

theorem blend_zero (h : t ≤ start) : blend t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (sub_nonneg.mpr start_lt.le))

theorem blend_one (h : stop ≤ t) : blend t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr start_lt)).mpr
    (by linarith))

theorem blend_mem (t : ℝ) : blend t ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

end MountainPasses.Ridge
