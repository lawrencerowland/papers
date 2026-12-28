import Certificate.Measured

noncomputable section
namespace Route

def shrink (β : ℝ) := β/(2*(1+β))
def midway (I : Pair) := (I.1+I.2)/2
def blend (β D v : ℝ) := (v+β*D)/(1+β)

/-- A is a lower and B an upper bound on the reference level.
Use the actual minimum score, not just which side of the midpoint it lay on. -/
def adjust (β : ℝ) (I : Pair) (v : ℝ) : Pair :=
  let D := midway I
  if D ≤ v then (blend β D (min v I.2),min v I.2)
  else (max v I.1,blend β D (max v I.1))

def Contains (I : Pair) (L : ℝ) := I.1 ≤ L ∧ L ≤ I.2
def width (I : Pair) := I.2-I.1

variable {F : Menu} {x : Pair} {I : Pair} {α K β b A B C D v L R : ℝ}

theorem mono_hinge (hk : 0 ≤ K) (hc : C ≤ D) (x : Pair) :
    cost (hinge K D) x ≤ cost (hinge K C) x ∧
    cost (hinge K C) x ≤ cost (hinge K D) x + K*(D-C) := by
  rw [hinge_max hk,hinge_max hk]
  have he := mul_nonneg hk (sub_nonneg.mpr hc)
  exact ⟨max_le_max le_rfl (by linarith),
    max_le (by linarith [le_max_left x.1 (x.1+K*(x.2-D))])
      (by linarith [le_max_right x.1 (x.1+K*(x.2-D))])⟩

theorem probe_window (ha : 0 ≤ α) (hk : 0 ≤ K)
    (h : Floor F b α K L) (hw : Wins F (hinge K (b+α*D)) x)
    (hv : cost (hinge K (b+α*D)) x = v) :
    (D ≤ v → D ≤ L ∧ L ≤ v ∧ v ≤ L+K*α*(L-D)) ∧
    (v ≤ D → L ≤ D ∧ v ≤ L ∧ L ≤ v+K*α*(D-L)) := by
  have e := h.test ha hk hw
  rw [hv] at e
  obtain ⟨z,hz,he⟩ := (floor_iff ha hk).mp h
  constructor
  · intro k
    have l := e.1.mp k
    have m := add_le_add (le_refl b) (mul_le_mul_of_nonneg_left l ha)
    refine ⟨l,?_,?_⟩
    · exact he.ge.trans ((hz.2 _ hw.1).trans ((mono_hinge hk m x).1.trans_eq hv))
    linarith [(mono_hinge hk m z).2,hw.2 z hz.1]
  intro k
  have l := e.2.mp k
  have m := add_le_add (le_refl b) (mul_le_mul_of_nonneg_left l ha)
  refine ⟨l,?_,?_⟩
  · exact hv.ge.trans ((hw.2 _ hz.1).trans ((mono_hinge hk m z).1.trans_eq he))
  linarith [(mono_hinge hk m x).2,hz.2 x hw.1]

theorem adjust_bound (hβ : 0 ≤ β) (hi : Contains I L)
    (hv : (midway I ≤ v → midway I ≤ L ∧ L ≤ v ∧ v ≤ L+β*(L-midway I)) ∧
    (v ≤ midway I → L ≤ midway I ∧ v ≤ L ∧ L ≤ v+β*(midway I-L))) :
    Contains (adjust β I v) L ∧ width (adjust β I v) ≤ shrink β * width I := by
  have h : 0 < 1+β := by positivity
  have ht : 0 < 2*(1+β) := by positivity
  obtain ⟨a,b⟩ := hi
  unfold adjust
  dsimp only
  split
  next hd =>
    obtain ⟨_,hl,he⟩ := hv.1 hd
    have ub : min v I.2 ≤ I.2 := min_le_right _ _
    simp only [Contains,width,blend,shrink]
    refine ⟨⟨(div_le_iff₀ h).mpr ?_,le_min hl b⟩,?_⟩
    · linarith [min_le_left v I.2]
    unfold midway
    field_simp
    linarith [mul_le_mul_of_nonneg_left ub hβ]
  next hd =>
    obtain ⟨_,hl,he⟩ := hv.2 (le_of_not_ge hd)
    have lb : I.1 ≤ max v I.1 := le_max_right _ _
    simp only [Contains,width,blend,shrink]
    refine ⟨⟨max_le hl a,(le_div_iff₀ h).mpr ?_⟩,?_⟩
    · linarith [le_max_left v I.1]
    unfold midway
    field_simp
    linarith [mul_le_mul_of_nonneg_left lb hβ]

end Route
