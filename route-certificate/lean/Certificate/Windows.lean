import Certificate.Ladder

noncomputable section
open Set TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
namespace Route
namespace Bands

variable {F : Menu} {f h : Plane → ℝ} {N : Ruler} {x y : Pair} {shop : Shop}
variable {a b c d m q α L M R r : ℝ} {i j k t : ℕ}

def ready (F : Menu) (b α q : ℝ) := ∃ x ∈ F, Accepts b α q x

/-- The smallest climb after adding the survey allowance, among routes
coverable in q. An empty choice cannot witness a failure at this q. -/
def level (F : Menu) (α q : ℝ) :=
  sInf {v : ℝ | ∃ x ∈ F, x.1 ≤ q ∧ x.2+α*x.1 = v}

def band (F : Menu) (α q : ℝ) := Ioc (level F α q - 2*α*q) (level F α q)

def sweep (M R : ℝ) (k : ℕ) (B : ℝ → Set ℝ) :=
  ⋃ j ∈ Finset.range k, B (reach M R (j+1))

def passes (shop : Shop) (b α M R : ℝ) (k t : ℕ) :=
  Accepts b α (target shop b α M R k t) (reply shop b α M R k t)

theorem checked (ha : 0 < α) (hs : PricesUpTo F (1/α) shop)
    (h : Floor F b α (1/α) L) (size : k < 2^t) (hr : 0 < R)
    (hm : ∀ x ∈ F, m ≤ x.1) (wide : M ≤ m*R^(k+1))
    (hp : passes shop b α M R k t) :
    Guarded F b α (1/α) R (reply shop b α M R k t) := by
  have hk : 0 ≤ 1/α := by positivity
  exact ⟨(hs _ hk le_rfl _).1,hp.2,(secure_iff ha.le hk hr h).mpr
    (hp.1.trans (bracket_bound ha hs h size hr hm wide))⟩

theorem passes_iff (ha : 0 < α) (hs : PricesUpTo F (1/α) shop) :
    passes shop b α M R k t ↔ ready F b α (target shop b α M R k t) :=
  detect ha (hs _ (by positivity) le_rfl _)

theorem close_offer (ha : 0 < α) (h : Floor F b α (1/α) L) (hl : L < q) :
    ∃ x ∈ F, x.1 < q ∧ x.2+α*x.1 < b+2*α*q := by
  obtain ⟨x,hx,he⟩ := (floor_iff ha.le (by positivity)).mp h
  obtain ⟨hd,hc⟩ := opening_control ha he
  exact ⟨x,hx.1,hd.trans_lt hl,by linarith [mul_lt_mul_of_pos_left hl ha]⟩

def warning (F : Menu) (b α q : ℝ) :=
  ¬ready F b α q ∧ ∃ x ∈ F, x.1 < q ∧ x.2+α*x.1 < b+2*α*q

theorem locate (ha : 0 < α) (hs : PricesUpTo F (1/α) shop)
    (h : Floor F b α (1/α) L) (size : k < 2^t)
    (home : ready F b α M) (no : ¬passes shop b α M R k t) :
    ∃ j < k, warning F b α (reach M R (j+1)) := by
  obtain ⟨hi,hl,_⟩ := bracket ha hs h size M R
  have hup : ¬ready F b α (reach M R (index shop b α M R k t)) := mt (passes_iff ha hs).mpr no
  rcases hl with e|e
  · rw [e,start] at hup
    exact (hup home).elim
  have hne : index shop b α M R k t ≠ 0 := by
    intro hz
    rw [hz,start] at hup
    exact hup home
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  rw [hj] at hi hup e
  exact ⟨j,by omega,hup,close_offer ha h e⟩

theorem warning_band (h : warning F b α q) : b ∈ band F α q := by
  obtain ⟨hn,x,hx,hd,hc⟩ := h
  let V := {v : ℝ | ∃ x ∈ F, x.1 ≤ q ∧ x.2+α*x.1 = v}
  have hu : x.2+α*x.1 ∈ V := ⟨x,hx,hd.le,rfl⟩
  have hl : b ∈ lowerBounds V := by
    rintro _ ⟨y,hy,he,rfl⟩
    exact le_of_not_gt (fun ha => hn ⟨y,hy,he,ha.le⟩)
  change b ∈ Ioc (sInf V - 2*α*q) (sInf V)
  exact ⟨by linarith [csInf_le (show BddBelow V from ⟨b,hl⟩) hu],le_csInf ⟨_,hu⟩ hl⟩

/-- Outside the open-left bands, at most t comparisons and one ordinary
price recovery give the same kind of certificate as the full record. -/
theorem off_bands (ha : 0 < α) (hs : PricesUpTo F (1/α) shop)
    (h : Floor F b α (1/α) L) (size : k < 2^t) (hr : 0 < R)
    (hm : ∀ x ∈ F, m ≤ x.1) (wide : M ≤ m*R^(k+1))
    (home : ready F b α M) (off : b ∉ sweep M R k (band F α)) :
    passes shop b α M R k t ∧ Guarded F b α (1/α) R (reply shop b α M R k t) := by
  have hp : passes shop b α M R k t := by
    by_contra hn
    obtain ⟨j,hj,hw⟩ := locate ha hs h size home hn
    exact off (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr hj,warning_band hw⟩⟩)
  exact ⟨hp,checked ha hs h size hr hm wide hp⟩

end Bands
end Route
