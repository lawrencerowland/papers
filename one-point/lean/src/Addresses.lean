import Digits

/-! Read a labelled block by descending from any high enough level.
    The descent is stable, including at tile boundaries. -/
namespace Blue.Scale
noncomputable section
open Label
variable (D : Scale) {k t r n i j : ℕ} {s v : Word}

def descend (D : Scale) (s : Word) (t : ℕ) : ℕ → ℕ → Label
  | 0,_ => root s
  | n+1,k => child k (D.run k) (D.digit k t) (descend D s t n (k+1))

def loc (D : Scale) (s : Word) (k t : ℕ) := D.descend s t (t+1) k

def raw (D : Scale) (s : Word) (t : ℕ) : Bool :=
  if 2 ∣ t then (D.loc s 0 t).flag else !(D.loc s 0 t).flag

theorem high (s : Word) (l : t < D.p k) (n : ℕ) : D.descend s t n k = root s := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [descend, D.small_digit l,ih (lt_trans l (D.strict (Nat.lt_succ_self k)))]
    simp [child]

theorem early (s : Word) (l : t < D.p k) : D.loc s k t = root s := D.high s l _

theorem stable (s : Word) (l : t < k+n) : D.descend s t (n+1) k = D.descend s t n k := by
  induction n generalizing k with
  | zero =>
    have p : t < D.p k := lt_of_lt_of_le l (D.strict.id_le k)
    rw [D.high s p, D.high s p]
  | succ n ih =>
    simp only [descend]
    exact congrArg (child k (D.run k) (D.digit k t)) (ih (by omega : t < k+1+n))

theorem read (s : Word) (k t : ℕ) :
    D.loc s k t = child k (D.run k) (D.digit k t) (D.loc s (k+1) t) := by
  unfold loc
  rw [← D.stable s (by omega : t < k+(t+1)),descend]

theorem aligned_root (s : Word) (h : D.p k ∣ r) (l : i ≤ k) :
    D.loc s i r = D.loc s k r := by
  induction k,l using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [ih (Nat.dvd_trans (D.divides (Nat.le_succ k)) h),D.read s k r]
    rw [show D.digit k r = 0 by simpa [digit] using D.digit_shift h 0]
    simp [child]

theorem digit_inside (h : D.p k ∣ r) (p : i < D.p k) (l : k ≤ j) :
    D.digit j (r+i) = D.digit j r := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,e⟩ := D.divides l
  simp only [digit,e,←Nat.div_div_eq_div_mul, Nat.add_comm (D.p k * a) i,
    Nat.add_mul_div_left _ _ (D.positive k), Nat.div_eq_of_lt p,
    Nat.mul_div_cancel_left _ (D.positive k),Nat.zero_add]

theorem inside (s : Word) (h : D.p k ∣ r) (p : i < D.p k) (l : k ≤ j) :
    D.loc s j (r+i) = D.loc s j r := by
  by_cases z : j ≤ r+i+1
  · refine Nat.decreasingInduction' (P := fun b => D.loc s b (r+i) = D.loc s b r) ?_ z ?_
    · intro b _ q ih
      rw [D.read s b (r+i),D.read s b r,D.digit_inside h p (l.trans q),ih]
    · have v := D.strict.id_le (r+i+1)
      dsimp only
      rw [D.early s (by omega : r+i < D.p (r+i+1)),D.early s (by omega)]
  · have v := D.strict.id_le j
    rw [D.early s (by omega : r+i < D.p j),D.early s (by omega)]

theorem below (h : D.p k ∣ r) (a : Match k (D.loc v k (r+t)) (D.loc s k t))
    (l : i ≤ k) : Match i (D.loc v i (r+t)) (D.loc s i t) := by
  induction k,l using Nat.le_induction with
  | base => exact a
  | succ k _ ih =>
    apply ih (Nat.dvd_trans (D.divides (Nat.le_succ k)) h)
    rw [D.read v k (r+t),D.read s k t,D.digit_shift h]
    exact lower _ _ a

theorem flip_below (h : D.p k ∣ r)
    (a : D.loc v k (r+t) = dual (D.loc s k t))
    (l : i ≤ k) : D.loc v i (r+t) = dual (D.loc s i t) := by
  induction k,l using Nat.le_induction with
  | base => exact a
  | succ k _ ih =>
    apply ih (Nat.dvd_trans (D.divides (Nat.le_succ k)) h)
    rw [D.read v k (r+t),D.read s k t,D.digit_shift h,a,opposite]

theorem raw_copy (h : D.p k ∣ r) (a : Match k (D.loc v k (r+t)) (D.loc s k t)) :
    D.raw v (r+t) = D.raw s t := by
  have e := (D.below h a (Nat.zero_le _)).1
  simp only [raw,e,Nat.dvd_add_right (Nat.dvd_trans (D.even k) h)]

theorem clash (s : Word) (h : D.p (k+1) ∣ r) (l : D.region k t)
    (o : s k = false) (z : (D.loc s (k+1) r).bits k = true) :
    D.raw s (r+t) = (!(D.raw s t)) := by
  have p := lt_of_lt_of_le l.2 (D.longer k)
  have a : D.loc s k (r+t) = dual (D.loc s k t) := by
    rw [D.read s k (r+t),D.read s k t,D.inside s h p le_rfl,D.digit_shift h,
      D.is_second l,D.early s p]
    simp only [child,show (1:ℕ) ≠ 0 by decide,if_false,if_true,root, o,z]
    rfl
  have b := D.flip_below (Nat.dvd_trans (D.divides (Nat.le_succ k)) h) a (Nat.zero_le _)
  simp only [raw,Nat.dvd_add_right (Nat.dvd_trans (D.even _) h),b,dual]
  split <;> rfl

theorem outside (s v : Word) (e : ∀ k, D.region k t → s k = v k)
    (l : D.p i ≤ t) : D.loc s i t = D.loc v i t := by
  have p : ∃ k, t < D.p k := ⟨t+1,D.strict.id_le (t+1)⟩
  have q : i < Nat.find p := by
    by_contra! z
    exact (not_lt_of_ge ((D.strict.monotone z).trans l)) (Nat.find_spec p)
  let k := Nat.find p - 1
  have hi : t < D.p (k+1) := by
    dsimp only [k]
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec p
  have lo : D.p k ≤ t := le_of_not_gt (Nat.find_min p (by dsimp only [k];omega))
  have start : D.loc s k t = D.loc v k t := by
    rw [D.read s k t,D.read v k t,D.early s hi,D.early v hi,D.step_digit hi]
    have nr : t / D.p k ≠ 0 := by rw [Ne,Nat.div_eq_zero_iff (D.positive k)];omega
    by_cases u : t / D.p k = 1
    · have m : t < 2 * D.p k := (Nat.div_lt_iff_lt_mul (D.positive k)).mp (by omega)
      simp [child,root,u,e k ⟨lo,m⟩]
    · simp [child,root,nr,u]
  have le : i ≤ k := by dsimp only [k]; omega
  refine Nat.decreasingInduction (P := fun b => D.loc s b t = D.loc v b t) ?_ le start
  intro b ih
  rw [D.read s b t,D.read v b t,ih]

theorem raw_out (s v : Word) (e : ∀ k, D.region k t → s k = v k) :
    D.raw s t = D.raw v t := by
  by_cases h : D.p 0 ≤ t
  · simp only [raw,D.outside s v e h]
  · simp only [raw,D.early s (lt_of_not_ge h),D.early v (lt_of_not_ge h),root]

end
end Blue.Scale

#print axioms Blue.Scale.high
#print axioms Blue.Scale.early
#print axioms Blue.Scale.stable
#print axioms Blue.Scale.read
#print axioms Blue.Scale.aligned_root
#print axioms Blue.Scale.digit_inside
#print axioms Blue.Scale.inside
#print axioms Blue.Scale.below
#print axioms Blue.Scale.flip_below
#print axioms Blue.Scale.raw_copy
#print axioms Blue.Scale.clash
#print axioms Blue.Scale.outside
#print axioms Blue.Scale.raw_out
