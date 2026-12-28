import BudgetWidth.Sharp

/-! An observed resource vector h has radius e. For a varying observation the
reference is the true vector f. Each budget may have its own observation. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace BudgetWidth

variable {X : Type*} {d e f h g : X → ℝ} {b m M R : ℝ} {k : ℕ}

def Within (h e g : X → ℝ) := ∀ x, h x - e x ≤ g x ∧ g x ≤ h x + e x

def Works (d h e : X → ℝ) (R b : ℝ) :=
  ∃ x, ∀ g, Within h e g → g x ≤ b ∧ ∀ y, g y ≤ b → d x ≤ R * d y

def Test (d h e : X → ℝ) (R b : ℝ) :=
  ∃ x, h x + e x ≤ b ∧ ∀ y, h y - e y ≤ b → d x ≤ R * d y

def box (d h e ref : X → ℝ) : Data X Bool where
  d := d
  c s x := if s then h x + e x else h x - e x
  ref := ref

theorem all_iff (he : ∀ x, 0 ≤ e x) : Works d h e R b ↔ Test d h e R b := by
  constructor
  · rintro ⟨x,hx⟩
    have hi : Within h e (fun y => h y + e y) :=
      fun y => ⟨by dsimp; linarith [he y],le_rfl⟩
    have lo : Within h e (fun y => h y - e y) :=
      fun y => ⟨le_rfl,by dsimp; linarith [he y]⟩
    exact ⟨x,(hx _ hi).1,(hx _ lo).2⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨x, fun g hg => ⟨(hg x).2.trans hx,fun y hz => hy y ((hg y).1.trans hz)⟩⟩

theorem two_iff (he : ∀ x, 0 ≤ e x) (ref : X → ℝ) :
    Common (box d h e ref) R b ↔ Works d h e R b := by
  constructor
  · rintro ⟨x,hx⟩
    apply (all_iff he).mpr
    exact ⟨x,(hx true).1,(hx false).2⟩
  · rintro ⟨x,hx⟩
    refine ⟨x, fun s => hx ((box d h e ref).c s) ?_⟩
    intro y
    cases s <;> simp only [box, Bool.false_eq_true,if_false,if_true] <;>
      constructor <;> linarith [he y]

def double (e : X → ℝ) (x : X) := 2 * e x

def clamp (f e : X → ℝ) (b : ℝ) (x : X) :=
  max (f x - e x) (min b (f x + e x))

theorem clamp_ok (he : ∀ x, 0 ≤ e x) (b : ℝ) : Within f e (clamp f e b) := by
  intro x
  exact ⟨le_max_left _ _,max_le (by linarith [he x]) (min_le_right _ _)⟩

theorem clamp_lifts (he : ∀ x, 0 ≤ e x) (h : Works d (clamp f e b) e R b) :
    Works d f (double e) R b := by
  obtain ⟨x,hx,hc⟩ := (all_iff he).mp h
  apply (all_iff (e:=double e) (fun y => mul_nonneg (by norm_num) (he y))).mpr
  refine ⟨x,?_,fun y hy => hc y ?_⟩
  · unfold clamp at hx
    unfold double
    rcases le_total b (f x + e x) with h₁|h₁
    · rw [min_eq_left h₁] at hx
      linarith [he x,le_max_right (f x-e x) b,le_max_left (f x-e x) b]
    rw [min_eq_right h₁] at hx
    linarith [le_max_right (f x-e x) (f x+e x)]
  · unfold double at hy
    unfold clamp
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) ((min_le_left _ _).trans (by linarith [he y]))

theorem sweep_iff (he : ∀ x, 0 ≤ e x) :
    (∃ h, Within f e h ∧ ¬Works d h e R b) ↔ ¬Works d f (double e) R b := by
  constructor
  · rintro ⟨h,hh,hn⟩ ⟨x,hx⟩
    refine hn ⟨x,fun g hg => hx g ?_⟩
    intro y
    unfold double
    constructor <;> linarith [(hh y).1,(hh y).2,(hg y).1,(hg y).2]
  · exact fun no => ⟨_,clamp_ok he b,fun h => no (clamp_lifts he h)⟩

def fixed (d h e : X → ℝ) (M R : ℝ) :=
  {b | (∃ x, d x ≤ M ∧ h x + e x ≤ b) ∧ ¬Works d h e R b}

def varying (d f e : X → ℝ) (M R : ℝ) :=
  {b | (∃ x, d x ≤ M ∧ f x ≤ b) ∧ ∃ h, Within f e h ∧ ¬Works d h e R b}

theorem fixed_eq (he : ∀ x, 0 ≤ e x) :
    fixed d h e M R = loss (box d h e (fun x => h x + e x)) M R := by
  ext b
  exact and_congr_right fun _ => (not_congr (two_iff he _)).symm

theorem varying_eq (he : ∀ x, 0 ≤ e x) :
    varying d f e M R = loss (box d f (double e) f) M R := by
  ext b
  have h2 (x : X) : 0 ≤ double e x := mul_nonneg (by norm_num) (he x)
  exact and_congr_right fun _ =>
    (sweep_iff he).trans (not_congr (two_iff h2 _)).symm

variable {η : ℝ → ℝ}
def twice (η : ℝ → ℝ) (x : ℝ) := 2 * η x

theorem twice_mono (h : Monotone η) : Monotone (twice η) :=
  fun _ _ hxy => mul_le_mul_of_nonneg_left (h hxy) (by norm_num)

theorem box_control {u : X → ℝ} {v : ℝ} (hd : ∀ x, m ≤ d x) (he : ∀ x, 0 ≤ η (d x))
    (ha : ∀ x, d x ≤ M → f x + η (d x) ≤ u x + v) :
    Controlled (box d f (η ∘ d) u) m M v (twice η) := by
  refine ⟨hd,?_,?_⟩
  · intro x hx s
    have h := ha x hx
    cases s <;> simp only [box,Bool.false_eq_true,if_false,if_true,Function.comp_apply] <;>
      linarith [he x]
  · intro x _ s t
    cases s <;> cases t <;>
      simp only [box,Bool.false_eq_true,if_false,if_true,Function.comp_apply,twice] <;>
        linarith [he x]

theorem fixed_bound (hd : ∀ x, m ≤ d x) (hm : 0 < m) (hr : 1 < R)
    (hη : Monotone η) (h0 : 0 ≤ η m) (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) :
    volume (fixed d h (η ∘ d) M R) ≠ ∞ ∧
    volume.real (fixed d h (η ∘ d) M R) ≤ limit (twice η) 0 M R k := by
  have he (x) := h0.trans (hη (hd x))
  rw [fixed_eq (e:=η ∘ d) he]
  refine upper (box_control hd he ?_) hm hr le_rfl (twice_mono hη)
    (mul_nonneg (by norm_num) h0) lo hi
  intro x _
  simp

theorem varying_bound (hd : ∀ x, m ≤ d x) (hm : 0 < m) (hr : 1 < R)
    (hη : Monotone η) (h0 : 0 ≤ η m) (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) :
    volume (varying d f (η ∘ d) M R) ≠ ∞ ∧
    volume.real (varying d f (η ∘ d) M R) ≤ limit (twice (twice η)) (twice η M) M R k := by
  have he (x) := h0.trans (hη (hd x))
  have t0 : 0 ≤ twice η m := mul_nonneg (by norm_num) h0
  have ht := twice_mono hη
  have hm' := t0.trans (ht (small_base hm hr lo).le)
  rw [varying_eq (e:=η ∘ d) he]
  refine upper (box_control (η:=twice η) hd (fun x => t0.trans (ht (hd x))) ?_)
    hm hr hm' (twice_mono ht) (mul_nonneg (by norm_num) t0) lo hi
  exact fun _ hx => add_le_add le_rfl (ht hx)

/-- For each problem, the fixed centre is chosen once. Only the observation h
inside varying may change with the budget. -/
def widths (what : (Fin (k+1) → ℝ) → (Fin (k+1) → ℝ) → (Fin (k+1) → ℝ) → ℝ → ℝ → Set ℝ)
    (η : ℝ → ℝ) (m M R : ℝ) :=
  {u | ∃ d c : Fin (k+1) → ℝ, (∀ i, m ≤ d i ∧ d i ≤ M) ∧
    volume.real (what d c (η ∘ d) M R) = u}

theorem fixed_sharp (hm : 0 < m) (hr : 1 < R) (hη : Monotone η) (h0 : 0 ≤ η m)
    (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) :
    IsLUB (widths (k:=k) fixed η m M R) (limit (twice η) 0 M R k) := by
  have hp : Profile m M (twice η) (fun _ => 0) :=
    ⟨twice_mono hη,mul_nonneg (by norm_num) h0,le_rfl,fun _ _ _ => le_rfl⟩
  constructor
  · rintro _ ⟨_,_,hd,rfl⟩
    exact (fixed_bound (fun x => (hd x).1) hm hr hη h0 lo hi).2
  intro y hy
  refine (sharp hp hm hr lo hi).2 ?_
  rintro _ ⟨F,hf,hz,rfl⟩
  let c := fun i => F.c true i - η (F.d i)
  refine hy ⟨F.d,c,fun i => ⟨hf.lower i,(hz i).1⟩,?_⟩
  rw [fixed_eq (e:=η ∘ F.d) (fun i => h0.trans (hη (hf.lower i)))]
  have eq : box F.d c (η ∘ F.d) (fun i => c i + (η ∘ F.d) i) = F := by
    have hcost : (fun (s : Bool) i => if s then c i + η (F.d i) else c i - η (F.d i)) =
        F.c := by
      funext s i
      have hi : F.c true i - F.c false i = 2 * η (F.d i) := (hz i).2.1
      cases s <;> simp only [c,Bool.false_eq_true,if_false,if_true] <;> linarith
    have hbase : (fun i => c i + η (F.d i)) = F.ref := by
      funext i
      have hi : F.c true i - F.ref i = 0 := (hz i).2.2
      dsimp [c]; linarith
    simp only [box,Function.comp_apply,hcost,hbase]
  rw [eq]

theorem varying_sharp (hm : 0 < m) (hr : 1 < R) (hη : Monotone η) (h0 : 0 ≤ η m)
    (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) :
    IsLUB (widths (k:=k) varying η m M R)
      (limit (twice (twice η)) (twice η M) M R k) := by
  have mono := twice_mono hη
  have hp : Profile m M (twice (twice η)) (twice η) := by
    have ht : 0 ≤ twice η m := mul_nonneg (by norm_num) h0
    exact ⟨twice_mono mono,mul_nonneg (by norm_num) ht,
      ht.trans (mono (small_base hm hr lo).le),fun _ _ hx' => mono hx'⟩
  constructor
  · rintro _ ⟨_,_,hd,rfl⟩
    exact (varying_bound (fun x => (hd x).1) hm hr hη h0 lo hi).2
  intro y hy
  refine (sharp hp hm hr lo hi).2 ?_
  rintro _ ⟨F,hf,hz,rfl⟩
  refine hy ⟨F.d,F.ref,fun i => ⟨hf.lower i,(hz i).1⟩,?_⟩
  rw [varying_eq (e:=η ∘ F.d) (fun i => h0.trans (hη (hf.lower i)))]
  have eq : box F.d F.ref (double (η ∘ F.d)) F.ref = F := by
    have hcost : (fun (s : Bool) i => if s then F.ref i + double (η ∘ F.d) i
        else F.ref i - double (η ∘ F.d) i) = F.c := by
      funext s i
      have hi : F.c true i - F.c false i = 2 * double (η ∘ F.d) i := (hz i).2.1
      have hi' : F.c true i - F.ref i = double (η ∘ F.d) i := (hz i).2.2
      cases s <;> simp only [Bool.false_eq_true,if_false,if_true] <;> linarith
    simp only [box,hcost]
  rw [eq]

end BudgetWidth
