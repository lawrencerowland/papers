import BudgetWidth.Bound
/-! A matching family. Only two ordered states and k+1 choices are needed.
The function a fixes the offset of the reference from the upper cost. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BudgetWidth

variable {m M R r b : ℝ} {k : ℕ} {w a : ℝ → ℝ}

structure Profile (m M : ℝ) (w a : ℝ → ℝ) : Prop where
  width : Monotone w
  nonneg : 0 ≤ w m
  start : 0 ≤ a M
  offset : ∀ x, m ≤ x → x ≤ M → a x ≤ a M

def twoStateWidths (w a : ℝ → ℝ) (m M R : ℝ) (k : ℕ) : Set ℝ :=
  {s | ∃ F : Data (Fin (k+1)) Bool, Controlled F m M (a M) w ∧
    (∀ i, F.d i ≤ M ∧ F.c true i - F.c false i = w (F.d i) ∧
      F.c true i - F.ref i = a (F.d i)) ∧ volume.real (loss F M R) = s}

namespace Packing

def top (w : ℝ → ℝ) (M : ℝ) (i : ℕ) := (i+1 : ℝ) * (w M + 1)

def table (w a : ℝ → ℝ) (M r : ℝ) (k : ℕ) : Data (Fin (k+1)) Bool where
  d i := scale M r i.val
  c s i := top w M i.val - if s then 0 else w (scale M r i.val)
  ref i := top w M i.val - a (scale M r i.val)

def length (w a : ℝ → ℝ) (M r : ℝ) (i : ℕ) :=
  if i = 0 then a M else w (scale M r i)

def slot (w a : ℝ → ℝ) (M r : ℝ) (i : ℕ) :=
  Ico (top w M i - length w a M r i) (top w M i)

def slots (w a : ℝ → ℝ) (M r : ℝ) (k : ℕ) :=
  ⋃ i ∈ Finset.range (k+1), slot w a M r i

variable (hp : Profile m M w a) (hm : 0 < m) (hr : 1 < r) (hk : m*r^k < M)

include hm hr hk in
theorem bounds (i : ℕ) (hi : i ≤ k) : m ≤ scale M r i ∧ scale M r i ≤ M := by
  have rp : 0 < r := by linarith
  have dec := (scale_falls ((by positivity : 0 < m*r^k).trans hk) hr).antitone
  exact ⟨((lt_div_iff₀ (pow_pos rp _)).mpr hk).le.trans (dec hi),
    (dec (Nat.zero_le _)).trans_eq (scale_zero _ _)⟩

include hm hr hk hp in
theorem size (i : ℕ) (hi : i ≤ k) :
    0 ≤ length w a M r i ∧ (0 < i → length w a M r i = w (scale M r i)) ∧
      w (scale M r i) ≤ w M := by
  obtain ⟨h,h'⟩ := bounds hm hr hk i hi
  refine ⟨?_,fun e => if_neg (Nat.ne_of_gt e),hp.width h'⟩
  unfold length
  split
  · exact hp.start
  · exact hp.nonneg.trans (hp.width h)

include hm hr hk hp in
theorem separate {i j : ℕ} (h : i < j) (hj : j ≤ k) :
    top w M i ≤ top w M j - length w a M r j := by
  obtain ⟨u,v,z⟩ := size hp hm hr hk j hj
  have wlen := v (Nat.zero_le i |>.trans_lt h)
  have hcast : (i : ℝ)+1 ≤ j := by exact_mod_cast h
  have hn : 0 ≤ w M + 1 := by linarith
  unfold top
  linarith [mul_le_mul_of_nonneg_right hcast hn]

include hm hr hk hp in
theorem valid : Controlled (table w a M r k) m M (a M) w := by
  refine ⟨fun i => (bounds hm hr hk i.val (Nat.le_of_lt_succ i.isLt)).1,?_,?_⟩
  · intro i _ s
    obtain ⟨h,h'⟩ := bounds hm hr hk i.val (Nat.le_of_lt_succ i.isLt)
    have z := hp.offset _ h h'
    have u := hp.nonneg.trans (hp.width h)
    cases s <;> simp only [table, Bool.false_eq_true, if_false, if_true] <;> linarith
  · intro i _ s t
    obtain ⟨h,h'⟩ := bounds hm hr hk i.val (Nat.le_of_lt_succ i.isLt)
    have u := hp.nonneg.trans (hp.width h)
    cases s <;> cases t <;> simp only [table, Bool.false_eq_true, if_false, if_true] <;> linarith

include hm hr hk hp in
theorem example_mem (R : ℝ) :
    volume.real (loss (table w a M r k) M R) ∈ twoStateWidths w a m M R k := by
  refine ⟨_,valid hp hm hr hk,?_,rfl⟩
  intro i
  exact ⟨(bounds hm hr hk i.val (Nat.le_of_lt_succ i.isLt)).2,by simp [table],by simp [table]⟩

include hm hr hk hp in
theorem subset (hR : R < r) : slots w a M r k ⊆ loss (table w a M r k) M R := by
  intro b hb
  obtain ⟨i,h⟩ := mem_iUnion.mp hb
  obtain ⟨hi,hb⟩ := mem_iUnion.mp h
  have hil : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  change top w M i - length w a M r i ≤ b ∧ b < top w M i at hb
  constructor
  · refine ⟨⟨0,by omega⟩,(scale_zero M r).le,?_⟩
    change top w M 0 - a (scale M r 0) ≤ b
    rw [scale_zero]
    rcases Nat.eq_zero_or_pos i with e | he
    · subst i; simpa [length] using hb.1
    · have hz := (size hp hm hr hk 0 (Nat.zero_le _)).1
      simp only [length,if_true] at hz
      linarith [separate hp hm hr hk he hil]
  · rintro ⟨y,hy⟩
    have he : top w M y.val ≤ b := by simpa [table] using (hy true).1
    have hlate : y.val < i := by
      by_contra! h
      rcases h.eq_or_lt with e|e
      · rw [← e] at he; exact (not_le.mpr hb.2) he
      have hl := Nat.le_of_lt_succ y.isLt
      linarith [separate hp hm hr hk e hl,(size hp hm hr hk y.val hl).1]
    have hcost : (table w a M r k).c false ⟨i,Finset.mem_range.mp hi⟩ ≤ b := by
      simp only [table,Bool.false_eq_true,if_false]
      linarith [(size hp hm hr hk i hil).2.1 ((Nat.zero_le _).trans_lt hlate)]
    have hcmp : scale M r y.val ≤ R * scale M r i := (hy false).2 _ hcost
    have rp : 0 < r := by linarith
    have mp := (by positivity : 0 < m*r^k).trans hk
    have hstep := (scale_falls mp hr).antitone (show y.val+1 ≤ i from hlate)
    rw [scale_step M rp y.val] at hcmp
    have he' : R * scale M r i < r * scale M r i :=
      mul_lt_mul_of_pos_right hR (hm.trans_le (bounds hm hr hk i hil).1)
    exact (not_lt.mpr hcmp) (he'.trans_le (mul_le_mul_of_nonneg_left hstep rp.le))

include hm hr hk hp in
theorem total_slots : volume.real (slots w a M r k) =
    a M + ∑ i ∈ Finset.range k, w (scale M r (i+1)) := by
  have dis (i j : ℕ) (e : i < j) (hj : j ≤ k) :
      Disjoint (slot w a M r i) (slot w a M r j) := by
    exact Set.disjoint_left.mpr fun _ hx hy =>
      (not_le.mpr hx.2) ((separate hp hm hr hk e hj).trans hy.1)
  have hdis : Set.PairwiseDisjoint (↑(Finset.range (k+1))) (slot w a M r) := by
    intro i hi j hj h
    rcases lt_or_gt_of_ne h with e|e
    · exact dis i j e (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact (dis j i e (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).symm
  have hsum : volume.real (slots w a M r k) =
      ∑ i ∈ Finset.range (k+1), length w a M r i := by
    rw [slots,measureReal_biUnion_finset hdis (fun _ _ => measurableSet_Ico)
      (fun _ _ => by rw [slot,Real.volume_Ico]; exact ENNReal.ofReal_ne_top)]
    apply Finset.sum_congr rfl
    intro i hi
    have hn := (size hp hm hr hk i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
    rw [slot,Real.volume_real_Ico_of_le (by linarith)]
    ring
  rw [hsum,Finset.sum_range_succ']
  simp only [length,Nat.succ_ne_zero,if_false,if_true]
  rw [add_comm]

end Packing

theorem small_base (hm : 0 < m) (hr : 1 < R) (lo : m*R^k < M) : m < M := by
  calc
    m = m * 1 := (mul_one _).symm
    _ ≤ m * R^k := mul_le_mul_of_nonneg_left (one_le_pow₀ hr.le) hm.le
    _ < M := lo

theorem approach (hw : Monotone w) (hp : 0 < M) (hr : 1 < R) (k : ℕ) (t : ℝ) :
    Tendsto (fun r => t + ∑ i ∈ Finset.range k, w (scale M r (i+1)))
      (𝓝[>] R) (𝓝 (limit w t M R k)) := by
  apply tendsto_const_nhds.add
  apply tendsto_finset_sum
  intro i _
  apply (hw.tendsto_leftLim _).comp (f:=fun r => scale M r (i+1))
  have rp : 0 < R := by linarith
  have hc : ContinuousAt (fun r => scale M r (i+1)) R := by
    unfold scale
    fun_prop (disch:=positivity)
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr'
  exact div_lt_div_of_pos_left hp (pow_pos rp _) (pow_lt_pow_left₀ (show R < r from hr')
    rp.le (Nat.succ_ne_zero _))

/-- The upper bound for arbitrary sets of actions and states is sharp among
tables with only k+1 actions and two simultaneously ordered cost vectors. -/
theorem sharp (hp : Profile m M w a) (hm : 0 < m) (hr : 1 < R)
    (lo : m * R^k < M) (hi : M ≤ m * R^(k+1)) :
    IsLUB (twoStateWidths w a m M R k) (limit w (a M) M R k) := by
  have sm := (small_base hm hr lo).le
  have v0 := hp.start
  have w0 := hp.nonneg
  constructor
  · rintro _ ⟨_,hf,_,rfl⟩
    exact (upper hf hm hr v0 hp.width w0 lo hi).2
  intro y hy
  by_contra! lt
  have h1 : ContinuousAt (fun r => m*r^k) R := by fun_prop
  have h2 := approach hp.width (hm.trans_le sm) hr k (a M)
  have hk : ∀ᶠ r in 𝓝[>] R, m*r^k < M :=
    (h1.eventually (gt_mem_nhds lo)).filter_mono nhdsWithin_le_nhds
  have hy' : ∀ᶠ r in 𝓝[>] R, y < a M + ∑ i ∈ Finset.range k, w (scale M r (i+1)) :=
    h2.eventually (lt_mem_nhds lt)
  obtain ⟨r,hr',hrk,hyr⟩ := (eventually_mem_nhdsWithin.and (hk.and hy')).exists
  have rr := hr.trans (show R < r from hr')
  have hf := Packing.valid hp hm rr hrk
  have fin := (upper hf hm hr v0 hp.width w0 lo hi).1
  have hi' := measureReal_mono (Packing.subset hp hm rr hrk hr') fin
  rw [Packing.total_slots hp hm rr hrk] at hi'
  exact (not_lt.mpr (hi'.trans (hy (Packing.example_mem hp hm rr hrk R)))) hyr

end BudgetWidth
