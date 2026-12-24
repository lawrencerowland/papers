import Paired.PassLaw
import Mathlib.Analysis.PSeries

/-! §§8 and 10. The covering condition implies zero length. Enumerate
the complementary intervals in decreasing length, breaking ties by
their left endpoints. Every power of the rank times the gap length is
uniformly bounded. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
namespace Paired

variable {S : Set ℝ}

theorem box_null (h : BoxZero S) : volume S = 0 := by
  by_contra hn
  obtain ⟨ε,_,he,he'⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_of_ne_zero hn)
  have hp := ENNReal.ofReal_pos.mp he
  obtain ⟨C,hC⟩ := h 2
  obtain ⟨r,hr,hr'⟩ := exists_pos_mul_lt (sq_pos_of_pos hp) (max C (ε^2))
  have h₁ : r ≤ 1 := by
    by_contra! hl
    nlinarith [mul_lt_mul_of_pos_left hl (sq_pos_of_pos hp),
      mul_le_mul_of_nonneg_right (le_max_right C (ε^2)) hr.le]
  obtain ⟨A,ha,hh⟩ := hC r hr h₁
  have hs : S ⊆ ⋃ x ∈ A, Icc x (x+r) := by
    intro x hx
    obtain ⟨a,ha,hx'⟩ := hh _ hx
    exact mem_iUnion₂.mpr ⟨a,ha,hx'⟩
  have hu : volume S ≤ ENNReal.ofReal (A.card * r) := by
    apply (measure_mono hs).trans
    apply (measure_biUnion_finset_le A _).trans
    simp [Real.volume_Icc,ENNReal.ofReal_mul]
  have hlt : ε < A.card*r := lt_of_not_ge fun hle =>
    he'.not_ge (hu.trans (ENNReal.ofReal_le_ofReal hle))
  nlinarith [mul_le_mul_of_nonneg_right (ha.trans (le_max_left C (ε^2))) hr.le]

structure Thin (S : Set ℝ) : Prop where
  compact : IsCompact S
  nonempty : S.Nonempty
  bounds : S ⊆ Ioo (0:ℝ) 800
  small : BoxZero S

@[ext] structure Gap (S : Set ℝ) where
  a : ℝ
  b : ℝ
  left : a ∈ S
  right : b ∈ S
  up : a < b
  clear : ∀ x ∈ S, x ≤ a ∨ b ≤ x

namespace Gap

def size (g : Gap S) := g.b - g.a

theorem pos (g : Gap S) : 0 < g.size := sub_pos.mpr g.up

theorem apart (g u : Gap S) (h : g.a < u.a) : g.b ≤ u.a :=
  (g.clear _ u.left).resolve_left h.not_ge

theorem same {g u : Gap S} (h : g.a = u.a) : g = u := by
  have h₁ := g.clear _ u.right
  have h₂ := u.clear _ g.right
  exact Gap.ext h (le_antisymm (h₁.resolve_left (by linarith [u.up]))
    (h₂.resolve_left (by linarith [g.up])))

theorem split {g u : Gap S} (h : g ≠ u) : g.b ≤ u.a ∨ u.b ≤ g.a :=
  (lt_or_gt_of_ne (mt same h)).imp (g.apart u) (u.apart g)

theorem no_overlap : Pairwise (Function.onFun Disjoint (fun g : Gap S => Ioo g.a g.b)) := by
  intro g u h
  apply disjoint_left.mpr
  intro x hx hy
  rcases split h with hl|hl <;> linarith [hx.1,hx.2,hy.1,hy.2]

def earlier (u g : Gap S) := g.size < u.size ∨ g.size = u.size ∧ u.a ≤ g.a

theorem earlier_self (g : Gap S) : earlier g g := Or.inr ⟨rfl,le_rfl⟩
theorem earlier_size {u g : Gap S} (h : earlier u g) : g.size ≤ u.size :=
  h.elim le_of_lt fun hh => hh.1.le

theorem earlier_trans {u g v : Gap S} (h : earlier u g) (k : earlier g v) : earlier u v := by
  rcases h with h|⟨h,h'⟩
  · exact Or.inl ((earlier_size k).trans_lt h)
  rcases k with k|⟨k,k'⟩
  · exact Or.inl (k.trans_eq h)
  exact Or.inr ⟨k.trans h,h'.trans k'⟩

theorem earlier_cases (g u : Gap S) : earlier u g ∨ earlier g u := by
  rcases lt_trichotomy g.size u.size with h|h|h
  · exact Or.inl (Or.inl h)
  · rcases le_total u.a g.a with h'|h'
    · exact Or.inl (Or.inr ⟨h,h'⟩)
    exact Or.inr (Or.inr ⟨h.symm,h'⟩)
  exact Or.inr (Or.inl h)

theorem earlier_eq {g u : Gap S} (h : earlier u g) (k : earlier g u) : u = g := by
  have h₁ := earlier_size h
  have h₂ := earlier_size k
  exact same (le_antisymm (h.resolve_left (not_lt.mpr h₂)).2 (k.resolve_left (not_lt.mpr h₁)).2)

def beforeSet (g : Gap S) := {u | earlier u g}

theorem size_scale (h : Thin S) (g : Gap S) : g.size/1000 ≤ 1 := by
  unfold size
  linarith [(h.bounds g.right).2,(h.bounds g.left).1]

theorem capacity (g : Gap S) (A : Finset ℝ)
    (ha : ∀ x ∈ S, ∃ a ∈ A, x ∈ Icc a (a+g.size/1000))
    (T : Finset (Gap S)) (ht : ↑T ⊆ g.beforeSet) : T.card ≤ A.card := by
  classical
  choose p hp hq using (fun u : Gap S => ha u.a u.left)
  refine Finset.card_le_card_of_injOn p (fun u _ => hp u) ?_
  intro u hu v hv he
  have h₁ := earlier_size (ht hu)
  have h₂ := earlier_size (ht hv)
  have h₃ := hq u
  have h₄ := hq v
  rw [he] at h₃
  have h₅ := g.pos
  by_contra hn
  unfold size at *
  rcases split hn with h|h <;> linarith [h₃.1,h₃.2,h₄.1,h₄.2]

theorem finite (h : Thin S) (g : Gap S) : g.beforeSet.Finite := by
  obtain ⟨_,hc⟩ := h.small 1
  obtain ⟨A,_,ha⟩ := hc _ (div_pos g.pos (by norm_num)) (size_scale h g)
  by_contra hn
  obtain ⟨T,ht,hh⟩ := Set.Infinite.exists_subset_card_eq hn (A.card+1)
  have := g.capacity A ha T ht
  omega

def index (g : Gap S) := g.beforeSet.ncard

theorem index_card (h : Thin S) (g : Gap S) : g.index = (finite h g).toFinset.card :=
  (Set.ncard_eq_toFinset_card _ _)

theorem index_pos (h : Thin S) (g : Gap S) : 0 < g.index := by
  rw [index_card h]
  exact Finset.card_pos.mpr ⟨g,(finite h g).mem_toFinset.mpr g.earlier_self⟩

theorem index_strict (h : Thin S) {u g : Gap S} (he : earlier u g) (hne : u ≠ g) :
    u.index < g.index := by
  rw [index_card h u,index_card h g]
  apply Finset.card_lt_card
  refine ⟨fun v hv => (finite h g).mem_toFinset.mpr
    (earlier_trans ((finite h u).mem_toFinset.mp hv) he),?_⟩
  intro hc
  exact hne (earlier_eq he ((finite h u).mem_toFinset.mp
    (hc ((finite h g).mem_toFinset.mpr g.earlier_self))))

theorem index_inj (h : Thin S) : Function.Injective (@index S) := by
  intro g u he
  by_contra hn
  rcases earlier_cases g u with hi|hi
  · exact (index_strict h hi (Ne.symm hn)).ne he.symm
  exact (index_strict h hi hn).ne he

theorem fast (h : Thin S) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Gap S, (g.index:ℝ)^k * g.size ≤ C := by
  obtain ⟨C,hC⟩ := h.small k
  refine ⟨max 1 (1000*C),lt_max_of_lt_left (by norm_num),?_⟩
  intro g
  obtain ⟨A,hA,ha⟩ := hC _ (div_pos g.pos (by norm_num)) (size_scale h g)
  have hle : g.index ≤ A.card := by
    rw [index_card h]
    apply g.capacity A ha
    simp
  have hb : (g.index:ℝ)^k ≤ (A.card:ℝ)^k :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) _
  exact (mul_le_mul_of_nonneg_right hb g.pos.le).trans
    (le_trans (by linarith : (A.card:ℝ)^k * g.size ≤ 1000*C) (le_max_right _ _))

end Gap
end Paired
