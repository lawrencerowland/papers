import Water.Band

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses

/-! Area readings and a quantitative connected-family argument.
No monotonicity of the reported values is needed for the global estimate. -/

def dry (f : ℂ → ℝ) (t : ℝ) := (law f).real (Ici t)

def Fits (f : ℂ → ℝ) (A : ℝ → ℝ) (T : Set ℝ) (δ : ℝ) : Prop :=
  ∀ t ∈ T, |dry f t - A t| ≤ δ

def Family (ω : ℝ → ℝ) (M R : ℝ) (P Q : ℂ) (S : Set C(disc,ℝ)) : Prop :=
  IsPreconnected S ∧ ∀ F ∈ S,
    InteriorPass (onPlane F) P Q (passMap P Q F) ∧
    Budget ω M (onPlane F) ∧ Room (onPlane F) P Q (passMap P Q F) R

def Survey (S : Set C(disc,ℝ)) (A : ℝ → ℝ) (T : Set ℝ) (δ : ℝ) : Prop :=
  (∀ t ∈ T, A t ∈ Icc (0:ℝ) 1) ∧ ∀ F ∈ S, Fits (onPlane F) A T δ

variable {ω A : ℝ → ℝ} {M R ε δ a b t D : ℝ}
  {T : Set ℝ} {P Q : ℂ} {S : Set C(disc,ℝ)} {F G : C(disc,ℝ)}

theorem band_dry (f : ℂ → ℝ) (t : ℝ) (he : 0 < ε) :
    2*ε * density (law f) (t+ε) ε ≤ dry f t - dry f (t+2*ε) := by
  rw [density_interval, mul_div_cancel₀ _ (by positivity : 2*ε ≠ 0),dry,dry,
    ← measureReal_diff (Ici_subset_Ici.mpr (by linarith : t ≤ t+2*ε)) measurableSet_Ici,
    Ici_diff_Ici]
  refine measureReal_mono ?_
  intro x hx
  constructor <;> linarith [hx.1,hx.2]

theorem Family.intermediate (h : Family ω M R P Q S) (hF : F ∈ S) (hG : G ∈ S)
    (ht : t ∈ Icc (passMap P Q F) (passMap P Q G)) :
    ∃ H ∈ S, passMap P Q H = t := by
  have hi := (h.2 F hF).1
  exact h.1.intermediate_value hF hG (passMap_lipschitz
    (inside_subset hi.left) (inside_subset hi.right)).continuous.continuousOn ht

def Cost (S : Set C(disc,ℝ)) (P Q : ℂ) (ε D : ℝ) : Prop :=
  ∀ F ∈ S, D ≤ density (law (onPlane F)) (passMap P Q F) ε

theorem charge (h : Family ω M R P Q S) (hs : Survey S A T δ)
    (hc : Cost S P Q ε D) (he : 0 < ε) (hF : F ∈ S) (hG : G ∈ S)
    (ht : t+ε ∈ Icc (passMap P Q F) (passMap P Q G))
    (hl : t ∈ T) (hr : t+2*ε ∈ T) :
    2*ε*(D-δ/ε) ≤ A t - A (t+2*ε) := by
  obtain ⟨H,hH,hh⟩ := h.intermediate hF hG ht
  have h1 := hc H hH
  rw [hh] at h1
  have h2 := (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*ε)).trans
    (band_dry (onPlane H) t he)
  have h3 := (abs_le.mp (hs.2 H hH _ hl)).2
  have h4 := (abs_le.mp (hs.2 H hH _ hr)).1
  rw [show 2*ε*(D-δ/ε) = 2*ε*D-2*δ by field_simp]
  linarith

theorem telescope (A : ℝ → ℝ) (t u p : ℝ) (n : ℕ)
    (hs : ∀ i : ℕ, i < n → p ≤ A (t+i*u) - A (t+i*u+u)) :
    n*p ≤ A t - A (t+n*u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlast := hs n (Nat.lt_succ_self n)
    have hfirst := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,← add_assoc]
    linarith

theorem block (h : Family ω M R P Q S) (hs : Survey S A T δ)
    (hc : Cost S P Q ε D) (he : 0 < ε) (hF : F ∈ S) (hG : G ∈ S)
    (n : ℕ) (hedge : ∀ i : ℕ, i ≤ n → t+i*(2*ε) ∈ T)
    (hmid : ∀ i : ℕ, i < n → t+i*(2*ε)+ε ∈ Icc (passMap P Q F) (passMap P Q G)) :
    n*(2*ε)*(D-δ/ε) ≤ A t - A (t+n*(2*ε)) := by
  rw [mul_assoc]
  apply telescope
  intro i hi
  have hright := hedge (i+1) hi
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc] at hright
  exact charge h hs hc he hF hG (hmid i hi) (hedge i hi.le) hright

/-- A stepped series of observed levels prices the swept interval.
The choice of t allows an arbitrary offset to the first observed midpoint. -/
theorem price (h : Family ω M R P Q S) (hs : Survey S A T δ)
    (hc : Cost S P Q ε D) (he : 0 < ε) (hD : δ/ε < D) (hF : F ∈ S) (hG : G ∈ S)
    (hfirst : passMap P Q F ≤ t+ε) (hlast : t+ε ≤ passMap P Q G)
    (hedge : ∀ i : ℕ, t+i*(2*ε) ≤ passMap P Q G+ε → t+i*(2*ε) ∈ T) :
    ∃ y ∈ T, y ≤ passMap P Q G+ε ∧
      (passMap P Q G - (t+ε)) * (D-δ/ε) < A t - A y := by
  let l := passMap P Q G - (t+ε)
  have hl : 0 ≤ l := sub_nonneg.mpr hlast
  let n := ⌊l/(2*ε)⌋₊ + 1
  have hu : 0 < 2*ε := by positivity
  have hfloor := (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg hl hu.le))
  have hlt : l < (n:ℝ)*(2*ε) := by
    unfold n
    rw [Nat.cast_add,Nat.cast_one]
    exact (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one _)
  have hle : t+n*(2*ε) ≤ passMap P Q G+ε := by
    unfold n
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    unfold l at *
    linarith
  have hedge' (i : ℕ) (hi : i ≤ n) : t+i*(2*ε) ∈ T :=
    hedge i (le_trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hu.le) _) hle)
  have hmid (i : ℕ) (hi : i < n) :
      t+i*(2*ε)+ε ∈ Icc (passMap P Q F) (passMap P Q G) := by
    have hil : (i:ℝ)*(2*ε) ≤ l := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ hi)) hu.le).trans hfloor
    unfold l at hil
    exact ⟨by linarith [show 0 ≤ (i:ℝ)*(2*ε) by positivity],by linarith⟩
  exact ⟨_,hedge' n le_rfl,hle,(mul_lt_mul_of_pos_right hlt (sub_pos.mpr hD)).trans_le
    (block h hs hc he hF hG n hedge' hmid)⟩

theorem price_le_one (h : Family ω M R P Q S) (hs : Survey S A T δ)
    (hc : Cost S P Q ε D) (he : 0 < ε) (hD : δ/ε < D) (hF : F ∈ S) (hG : G ∈ S)
    (hfirst : passMap P Q F ≤ t+ε)
    (hedge : ∀ i : ℕ, t+i*(2*ε) ≤ passMap P Q G+ε → t+i*(2*ε) ∈ T) :
    passMap P Q G - (t+ε) < 1 / (D-δ/ε) := by
  rcases lt_or_ge (passMap P Q G) (t+ε) with h' | h'
  · exact (sub_neg.mpr h').trans (div_pos one_pos (sub_pos.mpr hD))
  obtain ⟨y,hy,_,hprice⟩ := price h hs hc he hD hF hG hfirst h' hedge
  have ht : t ∈ T := by
    simpa using hedge 0 (by simp; linarith)
  exact (lt_div_iff₀ (sub_pos.mpr hD)).mpr
    (hprice.trans_le ((sub_le_self _ (hs.1 _ hy).1).trans (hs.1 _ ht).2))

/-- Local mass, useful when the same monotone report is kept as the
accuracy changes. -/
theorem local_sweep (h : Family ω M R P Q S) (hs : Survey S A T δ)
    (hc : Cost S P Q ε D) (he : 0 < ε) (hD : δ/ε < D) (hF : F ∈ S) (hG : G ∈ S)
    (hfg : passMap P Q F ≤ passMap P Q G)
    (hall : Icc (passMap P Q F-ε) (passMap P Q G+ε) ⊆ T)
    (hmono : AntitoneOn A T) :
    (passMap P Q G - passMap P Q F) * (D-δ/ε) <
      A (passMap P Q F-ε) - A (passMap P Q G+ε) := by
  let t := passMap P Q F - ε
  have ht : t+ε = passMap P Q F := sub_add_cancel _ _
  obtain ⟨y,hy,hle,hp⟩ := price h hs hc he hD hF hG ht.ge (ht.trans_le hfg)
    (fun i hi => hall ⟨le_add_of_nonneg_right (by positivity),hi⟩)
  rw [ht] at hp
  exact hp.trans_le (sub_le_sub_left (hmono hy
    (hall (right_mem_Icc.mpr (by linarith))) hle) _)

/-- Uniform error δ from one report at every relevant level. -/
theorem sweep (h : Family ω M R P Q S) (hs : Survey S A T δ)
    (hc : Cost S P Q ε D) (he : 0 < ε) (hD : δ/ε < D) (hF : F ∈ S) (hG : G ∈ S)
    (hall : Icc (passMap P Q F-ε) (passMap P Q G+ε) ⊆ T) :
    passMap P Q G - passMap P Q F < 1 / (D-δ/ε) := by
  have ht := price_le_one h hs hc he hD hF hG
    (sub_add_cancel (passMap P Q F) ε).ge
    (fun i hi => hall ⟨le_add_of_nonneg_right (by positivity),hi⟩)
  rwa [sub_add_cancel] at ht

def grid (m : ℕ) (step : ℝ) : Set ℝ := {t | ∃ k : ℕ, k ≤ m ∧ t = k * step}

/-- The same bound with one mesh length of slack for equally spaced readings. -/
theorem grid_sweep (h : Family ω M R P Q S) {m : ℕ}
    (hs : Survey S A (grid m (2*ε)) δ)
    (hc : Cost S P Q ε D) (he : 0 < ε) (hD : δ/ε < D) (hF : F ∈ S) (hG : G ∈ S)
    (ha : ε ≤ passMap P Q F) (hb : passMap P Q G + ε ≤ m * (2*ε)) :
    passMap P Q G - passMap P Q F < 2*ε + 1 / (D-δ/ε) := by
  let k := ⌈(passMap P Q F-ε)/(2*ε)⌉₊
  have hu : 0 < 2*ε := by positivity
  have hk : passMap P Q F-ε ≤ k*(2*ε) := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have hk' : (k:ℝ)*(2*ε) < passMap P Q F-ε+2*ε := by
    have hl := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (div_nonneg (sub_nonneg.mpr ha) hu.le)) hu
    rw [add_mul,div_mul_cancel₀ _ hu.ne',one_mul] at hl
    exact hl
  have hl := price_le_one h hs hc he hD hF hG
    (t := k*(2*ε)) (by linarith) (by
      intro i hi
      refine ⟨k+i,?_,by rw [Nat.cast_add,add_mul]⟩
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_add]
      apply le_of_mul_le_mul_right _ hu
      rw [add_mul]
      exact hi.trans hb)
  linarith

end Water
