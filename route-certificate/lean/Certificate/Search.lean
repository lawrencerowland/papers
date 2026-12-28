import Certificate.Bracket

noncomputable section
namespace Route

/-- An exact measured-ascent quote at any slope up to K. Ties need no priority. -/
abbrev Shop := ℝ → ℝ → Pair
def PricesUpTo (F : Menu) (K : ℝ) (q : Shop) :=
  ∀ k, 0 ≤ k → k ≤ K → ∀ w, Wins F (hinge k w) (q k w)

def search (q : Shop) (b α K : ℝ) (I : Pair) : ℕ → Pair
  | 0 => I
  | n+1 =>
    let J := search q b α K I n
    let w := b + α * midway J
    adjust (K*α) J (cost (hinge K w) (q K w))

def Accepts (b α U : ℝ) (x : Pair) := x.1 ≤ U ∧ Safe b α x
def choice (q : Shop) (b α U : ℝ) := q (1/α) (b-α*U)
def budget (q : Shop) (b α K R : ℝ) (I : Pair) (n : ℕ) :=
  R * (search q b α K I n).2

variable {F : Menu} {q : Shop} {I : Pair} {α K b L R T U : ℝ} {n : ℕ}

theorem search_interval (ha : 0 ≤ α) (hk : 0 ≤ K) (h : Floor F b α K L)
    (hq : PricesUpTo F K q) (hi : Contains I L) (n : ℕ) :
    let J := search q b α K I n
    Contains J L ∧ width J ≤ (shrink (K*α))^n * width I := by
  induction n with
  | zero => simp [search,hi]
  | succ n ih =>
    let J := search q b α K I n
    let w := b + α * midway J
    have hw := hq K hk le_rfl w
    have hd := adjust_bound (mul_nonneg hk ha) ih.1 (probe_window ha hk h hw rfl)
    refine ⟨hd.1,hd.2.trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (by unfold shrink; positivity)

theorem appropriate (ha : 0 < α) (hk : 1/α ≤ K) (hr : 0 < R)
    (ht : R ≤ T) (h : Floor F b α K L) (hq : PricesUpTo F K q)
    (hl : R*L ≤ U) (hu : U ≤ T*L) :
    ((∃ y, Guarded F b α K R y) → Accepts b α U (choice q b α U)) ∧
    (Accepts b α U (choice q b α U) → Guarded F b α K T (choice q b α U)) := by
  have hk' := (show 0 ≤ 1/α by positivity).trans hk
  have hw := hq (1/α) (by positivity) hk (b-α*U)
  constructor
  · rintro ⟨y,hy,hys,hc⟩
    exact (detect ha hw).mpr ⟨y,hy,((secure_iff ha.le hk' hr h).mp hc).trans hl,hys⟩
  intro h₁
  exact ⟨hw.1,h₁.2,(secure_iff ha.le hk' (hr.trans_le ht) h).mpr (h₁.1.trans hu)⟩

/-- n probes followed by a single recovery. Success is always checkable.
A failure rules out even the full price archive at the stricter target. -/
theorem approximate (ha : 0 < α) (hk : 1/α ≤ K) (hr : 0 < R) (ht : R ≤ T)
    (h : Floor F b α K L) (hq : PricesUpTo F K q) (hi : Contains I L)
    (he : R * (shrink (K*α))^n * width I ≤ (T-R) * I.1) :
    let U := budget q b α K R I n
    ((∃ y, Guarded F b α K R y) → Accepts b α U (choice q b α U)) ∧
    (Accepts b α U (choice q b α U) → Guarded F b α K T (choice q b α U)) := by
  obtain ⟨hs,hw⟩ := search_interval ha.le ((show 0 ≤ 1/α by positivity).trans hk) h hq hi n
  refine appropriate ha hk hr ht h hq (mul_le_mul_of_nonneg_left hs.2 hr.le) ?_
  unfold budget
  have hv : R * width (search q b α K I n) ≤ (T-R)*I.1 :=
    (mul_le_mul_of_nonneg_left hw hr.le).trans (by rw [← mul_assoc];exact he)
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hi.1 (sub_nonneg.mpr ht))
  unfold width at hv'
  linarith [mul_le_mul_of_nonneg_left hs.1 hr.le]

theorem three_calls (h : Floor F 412 1 1 L) (hq : PricesUpTo F 1 q)
    (hi : 5 ≤ L ∧ L ≤ 5.4) :
    let U := budget q 412 1 1 1.1 (5,5.4) 2
    ((∃ y, Guarded F 412 1 1 1.1 y) → Accepts 412 1 U (choice q 412 1 U)) ∧
    (Accepts 412 1 U (choice q 412 1 U) → Guarded F 412 1 1 1.11 (choice q 412 1 U)) :=
  approximate (I:=(5,5.4)) (n:=2) zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) h hq hi (by norm_num [shrink,width])

def loss (n : ℕ) : ℝ := 0.088/4^n

theorem exponential (h : Floor F 412 1 1 L) (hq : PricesUpTo F 1 q)
    (hi : 5 ≤ L ∧ L ≤ 5.4) (n : ℕ) :
    let U := budget q 412 1 1 1.1 (5,5.4) n
    ((∃ y, Guarded F 412 1 1 1.1 y) → Accepts 412 1 U (choice q 412 1 U)) ∧
    (Accepts 412 1 U (choice q 412 1 U) →
      Guarded F 412 1 1 (1.1+loss n) (choice q 412 1 U)) := by
  apply approximate (I:=(5,5.4)) (n:=n) zero_lt_one (by norm_num) (by norm_num)
    (by unfold loss;apply le_add_of_nonneg_right; positivity) h hq hi
  norm_num [shrink,width,loss,div_pow]
  ring_nf
  norm_num

end Route
