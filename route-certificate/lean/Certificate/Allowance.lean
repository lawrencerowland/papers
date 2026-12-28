import Certificate.Search

noncomputable section
namespace Route

/-- In the additional call the free allowance grows with distance.
This is not generally a price on ascent alone. -/
def adjusted (b α K : ℝ) (x : Pair) :=
  x.1 + (K/(1+K*α))*max (x.2-b-α*x.1) 0

def AdjustedWin (F : Menu) (b α K : ℝ) (x : Pair) :=
  x ∈ F ∧ ∀ y ∈ F, adjusted b α K x ≤ adjusted b α K y

def Realizes (F : Menu) (α : ℝ) (a : Pair → ℝ) :=
  ∀ y ∈ F, y.2-α*y.1 ≤ a y ∧ a y ≤ y.2+α*y.1

def AllClimbs (F : Menu) (b α R : ℝ) (x : Pair) :=
  x ∈ F ∧ ∀ a, Realizes F α a →
    a x ≤ b ∧ ∀ y ∈ F, a y ≤ b → x.1 ≤ R*y.1

variable {F : Menu} {x z : Pair} {b α K R L : ℝ}

theorem robust_all (ha : 0 ≤ α) (hf : ∀ y ∈ F, 0 ≤ y.1) :
    Robust F b α R x ↔ AllClimbs F b α R x := by
  constructor
  · rintro ⟨hx,hs,hr⟩
    refine ⟨hx,fun a he => ⟨(he x hx).2.trans hs,?_⟩⟩
    intro y hy hc
    exact hr y hy (by unfold Possible;linarith [(he y hy).1])
  rintro ⟨hx,h⟩
  have he (y) (hy : y ∈ F) : y.2 - α*y.1 ≤ y.2+α*y.1 := by
    linarith [mul_nonneg ha (hf y hy)]
  refine ⟨hx,(h (fun y => y.2+α*y.1) (fun y hy => ⟨he y hy,le_rfl⟩)).1,?_⟩
  intro y hy hc
  apply (h (fun z => z.2-α*z.1) (fun z hz => ⟨le_rfl,he z hz⟩)).2 y hy
  unfold Possible at hc
  linarith

theorem adjusted_eq (ha : 0 ≤ α) (hk : 0 ≤ K) (b : ℝ) (x : Pair) :
    adjusted b α K x = optimistic b α K x := by
  have hd := denom ha hk
  have hn := div_nonneg hk hd.le
  unfold adjusted optimistic
  rw [mul_max_of_nonneg _ _ hn,mul_zero,add_max,add_zero,max_comm]
  congr 1
  field_simp
  ring

theorem adjusted_floor (ha : 0 ≤ α) (hk : 0 ≤ K)
    (hz : AdjustedWin F b α K z) : Floor F b α K (adjusted b α K z) := by
  refine ⟨z,hz.1,(adjusted_eq ha hk _ _).symm,fun y hy => ?_⟩
  exact (hz.2 y hy).trans_eq (adjusted_eq ha hk _ _)

theorem same_optima (ha : 0 ≤ α) (hk : 0 ≤ K) (h : Floor F b α K L) :
    AdjustedWin F b α K x ↔ Wins F (hinge K (b+α*L)) x := by
  have hq := (floor_iff ha hk).mp h
  obtain ⟨y,hy,he,hm⟩ := h
  constructor
  · intro hx
    have hu := hx.2 _ hy
    rw [adjusted_eq ha hk,adjusted_eq ha hk,he] at hu
    exact ⟨hx.1,fun v hv => ((probe_le ha hk).mpr hu).trans (hq.le hv)⟩
  intro hx
  have hi := (probe_le ha hk).mp ((hx.2 _ hy).trans ((probe_le ha hk).mpr he.le))
  refine ⟨hx.1,fun v hv => ?_⟩
  rw [adjusted_eq ha hk,adjusted_eq ha hk]
  exact hi.trans (hm v hv)

/-- The first call uses a distance-dependent allowance. The second call
uses an ordinary price. Both can return any winning pair. -/
theorem adjusted_two (ha : 0 < α) (hk : 1/α ≤ K) (hr : 0 < R)
    (hz : AdjustedWin F b α K z)
    (hx : Wins F (hinge (1/α) (b-α*(R*adjusted b α K z))) x) :
    (Guarded F b α K R x ↔ ∃ y, Guarded F b α K R y) ∧
    (Guarded F b α K R x ↔ Accepts b α (R*adjusted b α K z) x) := by
  have hk' := (show 0 ≤ 1/α by positivity).trans hk
  obtain ⟨e,u⟩ := guard_test ha hk' hr (adjusted_floor ha.le hk' hz) hx
  exact ⟨e,u.trans (physical_score ha)⟩

end Route
