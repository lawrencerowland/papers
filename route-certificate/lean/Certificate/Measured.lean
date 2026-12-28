import Certificate.Basic

noncomputable section
namespace Route

/-- Distance, measured ascent. The possible error in ascent is α times distance. -/
def Safe (b α : ℝ) (x : Pair) := x.2 + α*x.1 ≤ b
def Possible (b α : ℝ) (x : Pair) := x.2 ≤ b + α*x.1

def Robust (F : Menu) (b α R : ℝ) (x : Pair) :=
  x ∈ F ∧ Safe b α x ∧ ∀ y ∈ F, Possible b α y → x.1 ≤ R*y.1

def linear (K b : ℝ) (c : ℝ) := K*(c-b)
def hinge (K w : ℝ) (c : ℝ) := K*max (c-w) 0

/-- The strongest lower bound on a possibly affordable distance that
can be read from the full set of measured-ascent prices. -/
def optimistic (b α K : ℝ) (x : Pair) :=
  max x.1 ((x.1+K*(x.2-b))/(1+K*α))

def Floor (F : Menu) (b α K L : ℝ) :=
  ∃ x ∈ F, optimistic b α K x = L ∧ ∀ y ∈ F, L ≤ optimistic b α K y

def Secure (F : Menu) (b α K R d : ℝ) :=
  ∀ G, Same (linear K b) F G → ∀ y ∈ G, Possible b α y → d ≤ R*y.1

def Guarded (F : Menu) (b α K R : ℝ) (x : Pair) :=
  x ∈ F ∧ Safe b α x ∧ Secure F b α K R x.1

variable {F G : Menu} {b α K w D L U d R : ℝ} {x y : Pair} {p : Fee}

theorem linear_mono (b : ℝ) (hk : 0 ≤ K) : Monotone (linear K b) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) hk

theorem hinge_max (hk : 0 ≤ K) (w : ℝ) (x : Pair) :
    cost (hinge K w) x = max x.1 (x.1+K*(x.2-w)) := by
  unfold cost hinge
  rw [mul_max_of_nonneg _ _ hk,mul_zero,add_max,max_comm,add_zero]

theorem hinge_allowed {k : ℝ} (hk : 0 ≤ k) (hle : k ≤ K) (b w : ℝ) :
    Allowed (linear K b) (hinge k w) := by
  have he : hinge k w = test (linear k w) 0 := by
    ext c
    unfold hinge test linear
    rw [mul_max_of_nonneg _ _ hk,mul_zero,neg_zero]
  rw [he]
  have h := test_allowed (linear_mono w hk) 0
  refine ⟨h.1,fun a c hc => (h.2 a c hc).trans ?_⟩
  unfold linear
  linarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hc)]

theorem denom (ha : 0 ≤ α) (hk : 0 ≤ K) : 0 < 1+K*α := by positivity

theorem probe_le (ha : 0 ≤ α) (hk : 0 ≤ K) :
    cost (hinge K (b+α*D)) x ≤ D ↔ optimistic b α K x ≤ D := by
  rw [hinge_max hk,optimistic,max_le_iff,max_le_iff,div_le_iff₀ (denom ha hk)]
  exact and_congr_right (fun _ => by constructor <;> intro h <;> linarith)

theorem le_probe (ha : 0 ≤ α) (hk : 0 ≤ K) :
    D ≤ cost (hinge K (b+α*D)) x ↔ D ≤ optimistic b α K x := by
  rw [hinge_max hk,optimistic,le_max_iff,le_max_iff,le_div_iff₀ (denom ha hk)]
  exact or_congr_right (by constructor <;> intro h <;> linarith)

theorem floor_iff (ha : 0 ≤ α) (hk : 0 ≤ K) :
    Floor F b α K L ↔ Quote F (hinge K (b+α*L)) L := by
  constructor
  · rintro ⟨x,hx,hl,hm⟩
    have e := le_antisymm ((probe_le ha hk).mpr hl.le) ((le_probe ha hk).mpr hl.ge)
    exact ⟨x,⟨hx,fun y hy => e.le.trans ((le_probe ha hk).mpr (hm y hy))⟩,e⟩
  rintro ⟨x,hx,he⟩
  exact ⟨x,hx.1,le_antisymm ((probe_le ha hk).mp he.le) ((le_probe ha hk).mp he.ge),
    fun y hy => (le_probe ha hk).mp (he.ge.trans (hx.2 y hy))⟩

theorem possible_eq (ha : 0 ≤ α) (hk : 0 ≤ K) (hc : Possible b α x) :
    optimistic b α K x = x.1 := by
  apply max_eq_left
  rw [div_le_iff₀ (denom ha hk)]
  unfold Possible at hc
  linarith [mul_le_mul_of_nonneg_left hc hk]

theorem Floor.bound (ha : 0 ≤ α) (hk : 0 ≤ K) (h : Floor F b α K L)
    (hx : x ∈ F) (hc : Possible b α x) : L ≤ x.1 := by
  obtain ⟨_,_,_,hm⟩ := h
  exact (hm x hx).trans_eq (possible_eq ha hk hc)

theorem Floor.same (ha : 0 ≤ α) (hk : 0 ≤ K) (h : Floor F b α K L)
    (e : Same (linear K b) F G) : Floor G b α K L :=
  (floor_iff ha hk).mpr (((floor_iff ha hk).mp h).same (hinge_allowed hk le_rfl _ _) e)

theorem Floor.test (ha : 0 ≤ α) (hk : 0 ≤ K) (h : Floor F b α K L)
    (hw : Wins F (hinge K (b+α*D)) x) :
    (D ≤ cost (hinge K (b+α*D)) x ↔ D ≤ L) ∧
    (cost (hinge K (b+α*D)) x ≤ D ↔ L ≤ D) := by
  obtain ⟨z,hz,hl,hm⟩ := h
  exact ⟨⟨fun e => ((le_probe ha hk).mp (e.trans (hw.2 _ hz))).trans_eq hl,
    fun e => (le_probe ha hk).mpr (e.trans (hm _ hw.1))⟩,
    ⟨fun e => (hm _ hw.1).trans ((probe_le ha hk).mp e),
    fun e => (hw.2 _ hz).trans ((probe_le ha hk).mpr (hl.le.trans e))⟩⟩

theorem physical_score (ha : 0 < α) :
    cost (hinge (1/α) (b-α*U)) x ≤ U ↔ x.1 ≤ U ∧ Safe b α x := by
  rw [hinge_max (by positivity : 0 ≤ 1/α),max_le_iff]
  unfold Safe
  rw [← le_sub_iff_add_le',one_div,inv_mul_le_iff₀ ha]
  exact and_congr_right (fun _ => by constructor <;> intro h <;> linarith)

theorem detect (ha : 0 < α) (hw : Wins F (hinge (1/α) (b-α*U)) x) :
    (x.1 ≤ U ∧ Safe b α x) ↔ ∃ y ∈ F, y.1 ≤ U ∧ Safe b α y := by
  refine ⟨fun hc => ⟨x,hw.1,hc⟩,?_⟩
  rintro ⟨y,hy,hc⟩
  exact (physical_score ha).mp ((hw.2 _ hy).trans ((physical_score ha).mpr hc))


theorem centred (hk : 0 ≤ K) (w : ℝ) : hinge K w = test (linear K w) 0 := by
  ext c
  unfold hinge test linear
  rw [mul_max_of_nonneg _ _ hk,mul_zero,neg_zero]

theorem secure_iff (ha : 0 ≤ α) (hk : 0 ≤ K) (hr : 0 < R)
    (h : Floor F b α K L) : Secure F b α K R d ↔ d ≤ R*L := by
  constructor
  · intro he
    by_contra! hd
    have hq := (floor_iff ha hk).mp h
    rw [centred hk] at hq
    obtain ⟨s,hs,hi,heq,hm⟩ :=
      hidden (b:=b+α*L) hq (by simp [linear]) hr hd
    have eq : Same (linear K b) F (addCap F (b+α*L) s) := by
      intro p hp
      apply heq p
      refine ⟨hp.1,fun a c hac => ?_⟩
      have e := hp.2 _ _ hac
      unfold linear at *
      linarith
    have hposs : Possible b α (s,b+α*L) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.le ha)
    exact (not_lt.mpr (he _ eq _ hm hposs)) hi
  intro hd G eq y hy hc
  exact hd.trans (mul_le_mul_of_nonneg_left ((h.same ha hk eq).bound ha hk hy hc) hr.le)

theorem Guarded.robust (h : Guarded F b α K R x) : Robust F b α R x :=
  ⟨h.1,h.2.1,h.2.2 F (fun _ _ _ => Iff.rfl)⟩

theorem nominate (ha : 0 ≤ α) (hk : 0 ≤ K) (hr : 0 < R)
    (h : Floor F b α K L) (hw : Wins F (hinge K (b+α*(d/R))) x) :
    Secure F b α K R d ↔ d/R ≤ cost (hinge K (b+α*(d/R))) x := by
  rw [secure_iff ha hk hr h,(h.test ha hk hw).1,div_le_iff₀' hr]

theorem guard_test (ha : 0 < α) (hk : 0 ≤ K) (hr : 0 < R)
    (h : Floor F b α K L) (hw : Wins F (hinge (1/α) (b-α*(R*L))) x) :
    (Guarded F b α K R x ↔ ∃ y, Guarded F b α K R y) ∧
    (Guarded F b α K R x ↔ cost (hinge (1/α) (b-α*(R*L))) x ≤ R*L) := by
  have he (y : Pair) : Guarded F b α K R y ↔ y ∈ F ∧ y.1 ≤ R*L ∧ Safe b α y := by
    rw [Guarded,secure_iff ha.le hk hr h]
    exact and_congr_right (fun _ => and_comm)
  rw [he,and_iff_right hw.1,physical_score ha]
  refine ⟨?_,Iff.rfl⟩
  simp only [he]
  exact detect ha hw

end Route
