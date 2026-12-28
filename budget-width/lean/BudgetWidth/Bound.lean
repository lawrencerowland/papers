import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightLim

/-! The width of the budgets at which a single decision cannot be certified.
No topology, enumeration or cardinal bound on the actions or states. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BudgetWidth

structure Data (X Ω : Type*) where
  d : X → ℝ
  c : Ω → X → ℝ
  ref : X → ℝ

variable {X Ω : Type*} {m M R v b q : ℝ} {k : ℕ} {w : ℝ → ℝ}

def Common (F : Data X Ω) (R b : ℝ) : Prop :=
  ∃ x, ∀ s, F.c s x ≤ b ∧ ∀ y, F.c s y ≤ b → F.d x ≤ R * F.d y

def Eligible (F : Data X Ω) (M b : ℝ) : Prop :=
  ∃ x, F.d x ≤ M ∧ F.ref x ≤ b

def loss (F : Data X Ω) (M R : ℝ) : Set ℝ :=
  {b | Eligible F M b ∧ ¬ Common F R b}

structure Controlled (F : Data X Ω) (m M v : ℝ) (w : ℝ → ℝ) : Prop where
  lower : ∀ x, m ≤ F.d x
  head : ∀ x, F.d x ≤ M → ∀ s, F.c s x ≤ F.ref x + v
  span : ∀ x, F.d x ≤ M → ∀ s t, F.c s x ≤ F.c t x + w (F.d x)

def scale (M R : ℝ) (j : ℕ) := M / R ^ j

theorem scale_zero (M R : ℝ) : scale M R 0 = M := by simp [scale]

theorem scale_step (M : ℝ) (hr : 0 < R) (j : ℕ) :
    scale M R j = R * scale M R (j+1) := by
  rw [scale, scale, pow_succ, div_mul_eq_div_div, mul_div_cancel₀ _ hr.ne']

theorem scale_falls (hM : 0 < M) (hr : 1 < R) : StrictAnti (scale M R) := by
  intro a b hab
  exact div_lt_div_of_pos_left hM (pow_pos (by linarith : 0 < R) _)
    (pow_lt_pow_right₀ hr hab)

def Safe (F : Data X Ω) (q b : ℝ) :=
  ∃ x, F.d x ≤ q ∧ ∀ s, F.c s x ≤ b

def entrance (F : Data X Ω) (M : ℝ) :=
  {b | Eligible F M b ∧ ¬ Safe F M b}

def gap (F : Data X Ω) (q : ℝ) :=
  {b | (∃ x, F.d x < q ∧ ∃ s, F.c s x ≤ b) ∧ ¬ Safe F q b}

def gaps (F : Data X Ω) (M R : ℝ) (k : ℕ) :=
  ⋃ i ∈ Finset.range k, gap F (scale M R (i+1))

theorem cover {F : Data X Ω} (hd : ∀ x, m ≤ F.d x)
    (hr : 0 < R) (stop : M ≤ m * R^(k+1)) :
    loss F M R ⊆ entrance F M ∪ gaps F M R k := by
  rintro b ⟨he, hn⟩
  by_contra outside
  have go (j : ℕ) (hj : j ≤ k) : Safe F (scale M R j) b := by
    induction j with
    | zero =>
      rw [scale_zero]
      exact of_not_not fun h => outside (Or.inl ⟨he, h⟩)
    | succ i ih =>
      obtain ⟨x,hx,hs⟩ := ih (by omega)
      have better : ∃ y, F.d y < scale M R (i+1) ∧ ∃ s, F.c s y ≤ b := by
        by_contra bad
        refine hn ⟨x, fun s => ⟨hs s,fun y hy => hx.trans ?_⟩⟩
        rw [scale_step M hr i]
        exact mul_le_mul_of_nonneg_left
          (le_of_not_gt fun h => bad ⟨y,h,s,hy⟩) hr.le
      by_contra no
      exact outside (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr
        ⟨Finset.mem_range.mpr hj,better,no⟩⟩))
  obtain ⟨x,hx,hs⟩ := go k le_rfl
  refine hn ⟨x,fun s => ⟨hs s,fun y _ => hx.trans ?_⟩⟩
  rw [scale_step M hr k]
  exact mul_le_mul_of_nonneg_left
    (((div_le_iff₀ (pow_pos hr _)).mpr stop).trans (hd y)) hr.le

theorem diameter (E : Set ℝ) (hv : 0 ≤ v)
    (h : ∀ a ∈ E, ∀ b ∈ E, b ≤ a + v) :
    volume E ≠ ∞ ∧ volume.real E ≤ v := by
  rcases E.eq_empty_or_nonempty with e | ⟨z,hz⟩
  · simp [e,hv]
  have base : BddBelow E := ⟨z-v,fun a ha => by linarith [h a ha z hz]⟩
  have inc : E ⊆ Icc (sInf E) (sInf E + v) := by
    intro b hb
    refine ⟨csInf_le base hb,sub_le_iff_le_add.mp (le_csInf ⟨z,hz⟩ ?_)⟩
    exact fun a ha => sub_le_iff_le_add.mpr (h a ha b hb)
  have fin : volume (Icc (sInf E) (sInf E + v)) ≠ ∞ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  refine ⟨ne_top_of_le_ne_top fin (measure_mono inc),(measureReal_mono inc fin).trans ?_⟩
  rw [Real.volume_real_Icc_of_le (by linarith)]
  linarith

theorem initial_bound {F : Data X Ω} (hf : Controlled F m M v w) (hv : 0 ≤ v) :
    volume (entrance F M) ≠ ∞ ∧ volume.real (entrance F M) ≤ v := by
  apply diameter _ hv
  rintro a ⟨⟨x,hx,hi⟩,_⟩ b ⟨_,no⟩
  exact le_of_not_gt fun h => no ⟨x,hx,fun s => (hf.head x hx s).trans
    (by linarith)⟩

theorem gap_bound {F : Data X Ω} (hf : Controlled F m M v w)
    (hw : Monotone w) (hw0 : 0 ≤ w m) (hlo : m < q) (hhi : q ≤ M) :
    volume (gap F q) ≠ ∞ ∧ volume.real (gap F q) ≤ Function.leftLim w q := by
  apply diameter _ (hw0.trans (hw.le_leftLim hlo))
  rintro a ⟨⟨x,hx,s,hs⟩,_⟩ b ⟨_,no⟩
  refine le_of_not_gt fun h => no ⟨x,hx.le,fun t => ?_⟩
  exact (hf.span x (hx.le.trans hhi) t s).trans
    ((add_le_add hs (hw.le_leftLim hx)).trans h.le)

def limit (w : ℝ → ℝ) (v M R : ℝ) (k : ℕ) :=
  v + ∑ i ∈ Finset.range k, Function.leftLim w (scale M R (i+1))

theorem upper {F : Data X Ω} (hf : Controlled F m M v w)
    (hm : 0 < m) (hr : 1 < R) (hv : 0 ≤ v)
    (hw : Monotone w) (hw0 : 0 ≤ w m)
    (lo : m * R^k < M) (hi : M ≤ m * R^(k+1)) :
    volume (loss F M R) ≠ ∞ ∧ volume.real (loss F M R) ≤ limit w v M R k := by
  have rp : 0 < R := by linarith
  have mp : 0 < M := (by positivity : 0 < m * R^k).trans lo
  have dec := (scale_falls mp hr).antitone
  have gg (i : ℕ) (hi : i ∈ Finset.range k) :
      volume (gap F (scale M R (i+1))) ≠ ∞ ∧
      volume.real (gap F (scale M R (i+1))) ≤ Function.leftLim w (scale M R (i+1)) :=
    gap_bound hf hw hw0
      (((lt_div_iff₀ (pow_pos rp k)).mpr lo).trans_le (dec (Finset.mem_range.mp hi)))
      ((dec (Nat.zero_le _)).trans_eq (scale_zero M R))
  have gfin : volume (gaps F M R k) ≠ ∞ :=
    (measure_biUnion_lt_top (μ:=volume) (f:=fun i => gap F (scale M R (i+1)))
      (Finset.range k).finite_toSet (fun i h => (gg i h).1.lt_top)).ne
  have eb := initial_bound hf hv
  have fin : volume (entrance F M ∪ gaps F M R k) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨eb.1,gfin⟩) (measure_union_le _ _)
  have inc := cover hf.lower rp hi
  refine ⟨ne_top_of_le_ne_top fin (measure_mono inc),
    (measureReal_mono inc fin).trans ((measureReal_union_le _ _).trans (add_le_add eb.2 ?_))⟩
  exact (measureReal_biUnion_finset_le (μ:=volume) (Finset.range k)
    (fun i => gap F (scale M R (i+1)))).trans (Finset.sum_le_sum fun i h => (gg i h).2)

end BudgetWidth
