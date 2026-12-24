import Paired.Gaps
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Allocate horizontal lengths. The two cumulative sums below use
exactly the same cuts, in order of height. No ordering of an infinite
collection of ramps by consecutive neighbours is needed. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Paired
namespace Gap

variable {S : Set ℝ}

def weight (g : Gap S) := 1 / (g.index:ℝ)^2

theorem weight_sum (h : Thin S) : Summable (@weight S) :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective (index_inj h)

def len (c : ℝ) (g : Gap S) := c * g.weight

theorem len_pos (h : Thin S) {c : ℝ} (hc : 0 < c) (g : Gap S) : 0 < len c g := by
  have hg := index_pos h g
  unfold len weight
  positivity

theorem len_sum (h : Thin S) (c : ℝ) : Summable (len c (S := S)) := (weight_sum h).mul_left c

theorem alloc (_h : Thin S) {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ (∑' g : Gap S, len c g) < δ := by
  obtain ⟨c,hc,hh⟩ := exists_pos_mul_lt hd (∑' g : Gap S, g.weight)
  exact ⟨c,hc,by unfold len; rw [tsum_mul_left,mul_comm];exact hh⟩

theorem rates (h : Thin S) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable (fun g : Gap S => g.size * ((len c g)⁻¹)^k) := by
  obtain ⟨C,hC,hh⟩ := fast h (2+2*k)
  refine Summable.of_nonneg_of_le (fun g => mul_nonneg g.pos.le (by
    have := len_pos h hc g; positivity)) ?_ ((weight_sum h).mul_left (C/c^k))
  intro g
  have hg : 0 < (g.index:ℝ) := by exact_mod_cast index_pos h g
  have hh' := hh g
  rw [pow_add,pow_mul] at hh'
  unfold len weight
  rw [mul_inv,one_div,inv_inv,mul_pow,inv_pow]
  field_simp
  convert hh' using 1
  ring

theorem size_sum (h : Thin S) : Summable (@size S) := by
  simpa using rates h zero_lt_one 0

def cut (w : Gap S → ℝ) (x : ℝ) (g : Gap S) := if g.b ≤ x then w g else 0
def cum (w : Gap S → ℝ) (x : ℝ) := ∑' g, cut w x g

theorem cut_sum {w : Gap S → ℝ} (hw : Summable w) (x : ℝ) : Summable (cut w x) := by
  exact hw.indicator {g | g.b ≤ x}

theorem prefix_mono {w : Gap S → ℝ} (hw : Summable w) (hp : ∀ g, 0 ≤ w g) :
    Monotone (cum w) := by
  intro x y h
  apply (cut_sum hw _).tsum_le_tsum _ (cut_sum hw _)
  intro g
  unfold cut
  split_ifs <;> first | exact le_rfl | exact hp _ | linarith

theorem prefix_nonneg {w : Gap S → ℝ} (hp : ∀ g, 0 ≤ w g) (x : ℝ) : 0 ≤ cum w x := by
  exact tsum_nonneg fun g => by unfold cut; split <;> first | exact le_rfl | exact hp g

theorem prefix_le {w : Gap S → ℝ} (hw : Summable w) (hp : ∀ g, 0 ≤ w g) (x : ℝ) :
    cum w x ≤ ∑' g, w g := by
  apply (cut_sum hw _).tsum_le_tsum _ hw
  intro g
  unfold cut
  split <;> first | exact le_rfl | exact hp g

theorem prefix_gap {w : Gap S → ℝ} (hw : Summable w) (g : Gap S) :
    cum w g.b = cum w g.a + w g := by
  classical
  have he : cut w g.b = fun u => cut w g.a u + if u = g then w g else 0 := by
    funext u
    by_cases h : u = g
    · subst u; simp [cut,g.up.not_ge]
    simp only [if_neg h,add_zero,cut]
    rcases split h with h'|h'
    · rw [if_pos (h'.trans g.up.le),if_pos h']
    rw [if_neg (h'.trans_lt u.up).not_ge,if_neg (g.up.trans (h'.trans_lt u.up)).not_ge]
  unfold cum
  rw [he,(cut_sum hw g.a).tsum_add (hasSum_ite_eq g (w g)).summable]
  simp

theorem prefix_min {w : Gap S → ℝ} {m : ℝ} (hm : IsLeast S m) :
    cum w m = 0 := by
  have he : cut w m = fun _ => 0 := funext fun g => if_neg ((hm.2 g.left).trans_lt g.up).not_ge
  rw [cum,he,tsum_zero]

theorem prefix_max {w : Gap S → ℝ} {M : ℝ} (hm : IsGreatest S M) :
    cum w M = ∑' g, w g := by
  exact tsum_congr fun g => if_pos (hm.2 g.right)

theorem bracket (h : Thin S) {m M x : ℝ} (hm : m ∈ S) (hM : M ∈ S)
    (hx : x ∈ Ioo m M) (hn : x ∉ S) :
    ∃ g : Gap S, x ∈ Ioo g.a g.b := by
  obtain ⟨a,ha⟩ := (h.compact.inter_right (isClosed_Iic (a := x))).exists_isGreatest
    ⟨m,hm,hx.1.le⟩
  obtain ⟨b,hb⟩ := (h.compact.inter_right (isClosed_Ici (a := x))).exists_isLeast
    ⟨M,hM,hx.2.le⟩
  have hl : a < x := lt_of_le_of_ne ha.1.2 (fun e => hn (e ▸ ha.1.1))
  have hr : x < b := lt_of_le_of_ne hb.1.2 (fun e => hn (e.symm ▸ hb.1.1))
  refine ⟨⟨a,b,ha.1.1,hb.1.1,hl.trans hr,?_⟩,hl,hr⟩
  intro t ht
  exact (le_total t x).imp (fun hu => ha.2 ⟨ht,hu⟩) (fun hu => hb.2 ⟨ht,hu⟩)

theorem volume_gaps (h : Thin S) {m x : ℝ} (hm : IsLeast S m) (hx : x ∈ S) :
    cum (@size S) x = x-m := by
  classical
  letI : Countable (Gap S) := Function.Injective.countable (index_inj h)
  let J := fun g : Gap S => if g.b ≤ x then Ioo g.a g.b else ∅
  have he : (⋃ g, J g) = Ioo m x \ S := by
    ext y
    rw [mem_iUnion,mem_diff]
    constructor
    · rintro ⟨g,hg⟩
      unfold J at hg
      split at hg
      next hq =>
        exact ⟨⟨(hm.2 g.left).trans_lt hg.1,hg.2.trans_le hq⟩,
          fun hy => (g.clear y hy).elim hg.1.not_ge hg.2.not_ge⟩
      exact (notMem_empty _ hg).elim
    rintro ⟨hy,hn⟩
    obtain ⟨g,hg⟩ := bracket h hm.1 hx hy hn
    exact ⟨g,by rw [show J g = Ioo g.a g.b by
      exact if_pos ((g.clear x hx).resolve_left (hg.1.trans hy.2).not_ge)];exact hg⟩
  have hsub (g : Gap S) : J g ⊆ Ioo g.a g.b := by
    unfold J; split <;> simp
  have hd : Pairwise (Function.onFun Disjoint J) :=
    fun i j hij => Disjoint.mono (hsub _) (hsub _) (no_overlap hij)
  have hm' (g : Gap S) : MeasurableSet (J g) := by
    unfold J; split <;> simp [measurableSet_Ioo]
  have hu (g : Gap S) : volume (J g) = ENNReal.ofReal (cut size x g) := by
    unfold J cut
    split <;> simp [Real.volume_Ioo,size]
  have hnull : volume (Ioo m x \ S) = volume (Ioo m x) := by
    apply measure_congr
    have hn : ∀ᵐ y : ℝ, y ∉ S := by simpa [ae_iff] using box_null h.small
    filter_upwards [hn] with y hy
    exact propext ⟨fun h => h.1,fun h => ⟨h,hy⟩⟩
  have hh := measure_iUnion (μ := volume) hd hm'
  rw [he,hnull,Real.volume_Ioo] at hh
  simp_rw [hu] at hh
  have hp (g : Gap S) : 0 ≤ cut size x g := by
    unfold cut; split <;> first | exact le_rfl | exact g.pos.le
  rw [← ENNReal.ofReal_tsum_of_nonneg hp (cut_sum (size_sum h) x)] at hh
  simpa [cum,ENNReal.toReal_ofReal (tsum_nonneg hp),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hm.2 hx))] using congrArg ENNReal.toReal hh.symm

end Gap
end Paired
