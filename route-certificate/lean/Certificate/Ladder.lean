import Certificate.Surveys

noncomputable section
open Set TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
namespace Route
namespace Bands

variable {F : Menu} {f h : Plane → ℝ} {N : Ruler} {x y : Pair} {shop : Shop}
variable {a b c d m q α L M R r : ℝ} {i j k t : ℕ}

def reach (M R : ℝ) (i : ℕ) := M/R^i

theorem start (M R : ℝ) : reach M R 0 = M := by simp [reach]

theorem next (M R : ℝ) (i : ℕ) : reach M R (i+1) = reach M R i / R := by
  rw [reach,reach,pow_succ,div_mul_eq_div_div]

theorem spacing (M : ℝ) (hr : 0 < R) (i : ℕ) :
    reach M R i = R * reach M R (i+1) := by
  rw [next,mul_div_cancel₀ _ hr.ne']

theorem decreasing (hm : 0 < M) (hr : 1 < R) :
    StrictAnti (reach M R) := by
  intro a b he
  exact div_lt_div_of_pos_left hm (pow_pos (by linarith : 0 < R) _)
    (pow_lt_pow_right₀ hr he)

theorem reach_pos (hm : 0 < M) (hr : 0 < R) (i : ℕ) : 0 < reach M R i :=
  div_pos hm (pow_pos hr _)

/-- One bit from one ordinary price comparison. -/
def under (shop : Shop) (b α q : ℝ) :=
  cost (hinge (1/α) (b+α*q)) (shop (1/α) (b+α*q)) < q

theorem under_iff (ha : 0 < α) (hs : PricesUpTo F (1/α) shop)
    (h : Floor F b α (1/α) L) (q : ℝ) : under shop b α q ↔ L < q := by
  have e : 0 ≤ 1/α := by positivity
  unfold under
  rw [← not_le,← not_le (a:=q) (b:=L),(h.test ha.le e (hs _ e le_rfl _)).1]

open Classical in
/-- At most t ordinary price comparisons. Only the selected half is visited. -/
def binary (p : ℕ → Prop) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | t+1, l, u =>
    if l = u then l else
    let j := (l+u+1)/2
    if p j then binary p t j u else binary p t l (j-1)

theorem split_limit {l u : ℕ} {p : ℕ → Prop}
    (hl : l = 0 ∨ p l) (hu : u = k ∨ ¬p (u+1)) (ho : l ≤ u) (hk : u ≤ k)
    (hsize : u-l < 2^t) :
    let i := binary p t l u
    i ≤ k ∧ (i = 0 ∨ p i) ∧ (i = k ∨ ¬p (i+1)) := by
  induction t generalizing l u with
  | zero =>
    rw [pow_zero] at hsize
    have he : l = u := by omega
    simpa only [binary,he] using And.intro hk (And.intro (he ▸ hl : u = 0 ∨ p u) hu)
  | succ t ih =>
    rw [pow_succ] at hsize
    dsimp only [binary]
    split
    next he =>
      subst u
      exact ⟨hk,hl,hu⟩
    next he =>
      split
      next hj => exact ih (Or.inr hj) hu (by omega) hk (by omega)
      next hj =>
        have hm : (l+u+1)/2-1+1 = (l+u+1)/2 := by omega
        exact ih hl (Or.inr (show ¬p ((l+u+1)/2-1+1) from hm.symm ▸ hj))
          (by omega) (by omega) (by omega)

def index (shop : Shop) (b α M R : ℝ) (k t : ℕ) :=
  binary (fun j => under shop b α (reach M R j)) t 0 k

def target (shop : Shop) (b α M R : ℝ) (k t : ℕ) :=
  reach M R (index shop b α M R k t)

def reply (shop : Shop) (b α M R : ℝ) (k t : ℕ) :=
  choice shop b α (target shop b α M R k t)

theorem bracket (ha : 0 < α) (hs : PricesUpTo F (1/α) shop)
    (h : Floor F b α (1/α) L) (size : k < 2^t) (M R : ℝ) :
    let i := index shop b α M R k t
    i ≤ k ∧ (i = 0 ∨ L < reach M R i) ∧ (i = k ∨ reach M R (i+1) ≤ L) := by
  have he := split_limit (p:=fun j => under shop b α (reach M R j))
    (l:=0) (u:=k) (Or.inl rfl) (Or.inl rfl) (Nat.zero_le _) le_rfl
    (show k-0 < 2^t by simpa using size)
  simpa only [index,under_iff ha hs h,not_lt] using he

theorem bracket_bound (ha : 0 < α) (hs : PricesUpTo F (1/α) shop)
    (h : Floor F b α (1/α) L) (size : k < 2^t) (hr : 0 < R)
    (hm : ∀ x ∈ F, m ≤ x.1) (wide : M ≤ m*R^(k+1)) :
    target shop b α M R k t ≤ R*L := by
  obtain ⟨_,_,hi⟩ := bracket ha hs h size M R
  have hlo : m ≤ L := by
    obtain ⟨z,hz,he,_⟩ := h
    exact (hm _ hz).trans ((le_max_left _ _).trans_eq he)
  rw [target,spacing M hr]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rcases hi with e|e
  · rw [e,reach]
    exact ((div_le_iff₀ (pow_pos hr _)).mpr wide).trans hlo
  exact e

end Bands
end Route
