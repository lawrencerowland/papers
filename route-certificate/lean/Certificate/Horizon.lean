import Certificate.Allowance

noncomputable section
namespace Route

/-- Two ordinary charges at the same rate. The first uses an upper
distance scale M. The result also holds whenever the first score is ≤ M. -/
def Opening (F : Menu) (b α M L : ℝ) :=
  Quote F (hinge (1/α) (b+α*M)) L

def Settled (F : Menu) (b α M R : ℝ) :=
  ∃ L, Opening F b α M L ∧ L ≤ M ∧ ∃ y ∈ F, Accepts b α (R*L) y

def TwoReadings (F : Menu) (b α M R : ℝ) (z x : Pair) :=
  Wins F (hinge (1/α) (b+α*M)) z ∧
    Wins F (hinge (1/α) (b-α*(R*cost (hinge (1/α) (b+α*M)) z))) x

variable {F G : Menu} {b α M R L d c q : ℝ} {x y z : Pair}

theorem opening_le (ha : 0 < α) (hl : Opening F b α M L) (hy : y ∈ F)
    (hd : y.1 ≤ M) (he : Possible b α y) : L ≤ y.1 := by
  have hc : y.2 ≤ b+α*M := he.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hd ha.le))
  have ht := Quote.le hl hy
  rwa [cost,hinge,max_eq_right (sub_nonpos.mpr hc),mul_zero,add_zero] at ht

theorem opening_bound (ha : 0 < α) (hl : Opening F b α M L) (hm : L ≤ M)
    (hy : y ∈ F) (he : Possible b α y) : L ≤ y.1 := by
  rcases le_total y.1 M with hd|hd
  · exact opening_le ha hl hy hd he
  exact hm.trans hd

theorem opening_control (ha : 0 < α)
    (hs : cost (hinge (1/α) (b+α*M)) z = L) :
    z.1 ≤ L ∧ z.2 + α*z.1 ≤ b+α*(M+L) := by
  rw [hinge_max (by positivity)] at hs
  obtain ⟨hd,hc⟩ := max_le_iff.mp hs.le
  rw [← le_sub_iff_add_le',one_div,inv_mul_le_iff₀ ha] at hc
  exact ⟨hd,by linarith⟩

theorem sound (ha : 0 < α) (hr : 0 ≤ R)
    (hl : Opening F b α M L) (hm : L ≤ M) (hx : x ∈ F)
    (hs : Accepts b α (R*L) x) : Guarded F b α (1/α) R x := by
  refine ⟨hx,hs.2,?_⟩
  intro G hg y hy he
  have hv := Quote.same hl (hinge_allowed (by positivity : 0 ≤ 1/α) le_rfl b _) hg
  exact hs.1.trans (mul_le_mul_of_nonneg_left (opening_bound ha hv hm hy he) hr)

theorem decided (ha : 0 < α) (ht : TwoReadings F b α M R z x) :
    let L := cost (hinge (1/α) (b+α*M)) z
    Settled F b α M R ↔ L ≤ M ∧ Accepts b α (R*L) x := by
  dsimp only
  constructor
  · rintro ⟨L,h₁,h₂,h₃⟩
    have e : L = cost (hinge (1/α) (b+α*M)) z := by
      obtain ⟨v,hv,rfl⟩ := h₁
      exact le_antisymm (hv.2 _ ht.1.1) (ht.1.2 _ hv.1)
    subst L
    exact ⟨h₂,(detect ha ht.2).mpr h₃⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨_,ht.1.quote,h₁,x,ht.2.1,h₂⟩

theorem Settled.result (ha : 0 < α) (hr : 0 ≤ R)
    (h : Settled F b α M R) (ht : TwoReadings F b α M R z x) :
    Guarded F b α (1/α) R x := by
  obtain ⟨h₁,h₂⟩ := (decided ha ht).mp h
  exact sound ha hr ht.1.quote h₁ ht.2.1 h₂

end Route
