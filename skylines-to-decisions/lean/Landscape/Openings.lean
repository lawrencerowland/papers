import Landscape.Valley

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map Route
open Detours.Descent (Account)
namespace Landscape.Many

variable {n : ℕ} {i j : Fin n} {x b d : ℝ}

/-- Disjoint open intervals of influence. The i-th map omits gate i. -/
def centre (j : Fin n) : ℝ := (j.val+1:ℝ)/(n+1:ℝ)

def offset (j : Fin n) (x : ℝ) := 2*((n+1:ℝ)*x-(j.val+1:ℝ))

theorem centre_mem (j : Fin n) : centre j ∈ Ioo (0:ℝ) 1 := by
  unfold centre
  have h : (j.val:ℝ) < (n:ℝ) := by exact_mod_cast j.isLt
  constructor
  · positivity
  exact (div_lt_one (by positivity : (0:ℝ)<n+1)).mpr (by linarith)

theorem centre_hit (j : Fin n) : offset j (centre j) = 0 := by
  unfold offset centre
  rw [mul_div_cancel₀ _ (show (n:ℝ)+1 ≠ 0 by positivity),sub_self,mul_zero]

theorem at_most_one (hi : |offset i x| < 1) (hj : |offset j x| < 1) : i = j := by
  rw [abs_lt,offset] at hi hj
  apply Fin.ext
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have e : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast h
    linarith
  have e : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast h
  linarith

def gap (i : Fin n) (x : ℝ) :=
  ∏ j ∈ Finset.univ.erase i, Real.smoothTransition ((offset j x)^2)

theorem gap_range (i : Fin n) (x : ℝ) : gap i x ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => smoothTransition.nonneg _),
    Finset.prod_le_one (fun _ _ => smoothTransition.nonneg _)
      (fun _ _ => smoothTransition.le_one _)⟩

theorem other_open (h : j ≠ i) : gap i (centre j) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ j⟩)
  rw [centre_hit,smoothTransition.zero_of_nonpos (by norm_num : (0:ℝ)^2 ≤ 0)]

theorem closed_at (h : ∀ j, j ≠ i → 1 ≤ |offset j x|) : gap i x = 1 := by
  refine Finset.prod_eq_one fun j hj => smoothTransition.one_of_one_le ?_
  have a := h j (Finset.mem_erase.mp hj).1
  nlinarith [sq_abs (offset j x)]

theorem own_closed (i : Fin n) : gap i (centre i) = 1 := by
  apply closed_at
  intro j h
  by_contra! hh
  exact h (at_most_one hh (by rw [centre_hit];norm_num))

theorem obstruction (hn : 2 ≤ n) (x : ℝ) : ∃ i : Fin n, gap i x = 1 := by
  by_cases h : ∃ j : Fin n, |offset j x| < 1
  · obtain ⟨i,hi⟩ := h
    exact ⟨i,closed_at (fun _ hj => le_of_not_gt fun h' => hj (at_most_one h' hi))⟩
  exact ⟨⟨0,by omega⟩,closed_at fun j _ => le_of_not_gt fun h' => h ⟨j,h'⟩⟩

def row (i : Fin n) : Valley where
  height x := 400 - 12 * gap i x
  smooth := by
    have smooth_gap : ContDiff ℝ ∞ (gap i) := by
      unfold gap
      apply contDiff_prod
      intro j _
      apply smoothTransition.contDiff.comp
      unfold offset
      fun_prop
    exact contDiff_const.sub (contDiff_const.mul smooth_gap)
  bounds x := by
    obtain ⟨l,u⟩ := gap_range i x
    constructor <;> linarith

def hill (i : Fin n) := base (row i)

def family (n : ℕ) : TerrainSet := Set.range (hill (n:=n))

theorem hills_ok (f : Plane → ℝ) (hf : f ∈ family n) : Admissible f := by
  obtain ⟨i,rfl⟩ := hf
  exact valid _

theorem edge_centre (i : Fin n) : edge (centre i) = 1 :=
  edge_one (abs_le.mpr ⟨by linarith [(centre_mem i).1],by linarith [(centre_mem i).2]⟩)

theorem gate (h : j ≠ i) : hill i (centre j,0) = 400 := by
  rw [hill,row_mid,edge_centre,one_mul]
  change 400-12*gap i (centre j) = 400
  rw [other_open h];ring

theorem block (i : Fin n) : hill i (centre i,0) = 388 := by
  rw [hill,row_mid,edge_centre,one_mul]
  change 400-12*gap i (centre i) = 388
  rw [own_closed];norm_num

theorem different_maps : Function.Injective (hill (n:=n)) := by
  intro i j h
  by_contra he
  have eq := congrFun h (centre i,0)
  rw [block,gate he] at eq
  norm_num at eq

theorem family_size (n : ℕ) : (family n).ncard = n := by
  rw [family,ncard_range_of_injective different_maps,Nat.card_eq_fintype_card,Fintype.card_fin]

theorem entry_cost (i : Fin n) (x : ℝ) : hill i (x,0) ≤ 400 := by
  rw [hill,row_mid]
  have h := (row i).bounds x
  exact (mul_le_of_le_one_left (by linarith [h.1] : 0 ≤ (row i).height x) (edge_le x)).trans h.2

theorem low (hn : 2 ≤ n) (x : ℝ) : ∃ i : Fin n, hill i (x,0) ≤ 388 := by
  obtain ⟨i,hi⟩ := obstruction hn x
  refine ⟨i,?_⟩
  rw [hill,row_mid]
  change edge x*(400-12*gap i x) ≤ 388
  rw [hi]
  linarith [edge_le x]

theorem no_walk (hn : 2 ≤ n) {N : Ruler} (h : Shared N (family n) b d) : 412 ≤ b := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨s,hs,hs'⟩ := visit T
  obtain ⟨i,hi⟩ := low hn (T.go s).1
  have co := cost_at (valid (row i)) (hT (hill i) ⟨i,rfl⟩) hs
  rw [show T.go s = ((T.go s).1,0) from Prod.ext rfl hs'] at co
  change 800 - hill i ((T.go s).1,0) ≤ b at co
  linarith

end Landscape.Many
