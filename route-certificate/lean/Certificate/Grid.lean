import Certificate.Panel

noncomputable section
namespace Route

variable {A B L t u : ℝ} {M : Finset ℝ} {n : ℕ}

theorem step_cover (ht : 0 < t) (hu : t ≤ u) (ha : A ≤ L)
    (hb : L ≤ A*(u/t)) : t*L ≤ u*A ∧ u*A ≤ u*L := by
  rw [← mul_div_assoc] at hb
  exact ⟨by linarith [(le_div_iff₀ ht).mp hb],
    mul_le_mul_of_nonneg_left ha (ht.le.trans hu)⟩

theorem grid (hA : 0 < A) (ht : 0 < t) (hu : t ≤ u) (n : ℕ) :
    ∃ M : Finset ℝ, M.card ≤ n+1 ∧ (∀ m ∈ M, 0 ≤ m) ∧
      Covers A (A*(u/t)^(n+1)) t u M := by
  classical
  have ux := ht.trans_le hu
  have r := div_pos ux ht
  induction n with
  | zero =>
    refine ⟨{u*A},by simp,?_,?_⟩
    · simpa using (mul_pos ux hA).le
    intro L ha hb
    exact ⟨_,Finset.mem_singleton_self _,step_cover ht hu ha (by simpa using hb)⟩
  | succ n ih =>
    obtain ⟨M,hc,hm,h⟩ := ih
    let C := A*(u/t)^(n+1)
    have hC : 0 < C := mul_pos hA (pow_pos r _)
    refine ⟨insert (u*C) M,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc),?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|h'
      · exact (mul_pos ux hC).le
      exact hm x h'
    intro L ha hb
    rcases le_total L C with lo|hi
    · obtain ⟨m,h₁,h₂⟩ := h L ha lo
      exact ⟨m,Finset.mem_insert_of_mem h₁,h₂⟩
    rw [pow_succ,← mul_assoc] at hb
    exact ⟨u*C,Finset.mem_insert_self _ _,step_cover ht hu hi hb⟩

theorem width_le (hA : 0 < A) (ht : 0 < t) (hu : t ≤ u) (hab : A ≤ B)
    (hc : Covers A B t u M) (hn : M.card ≤ n) : B ≤ A*(u/t)^n := by
  classical
  have hpos := ht.trans_le hu
  have r := div_pos hpos ht
  induction n generalizing M A with
  | zero =>
    have e := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    obtain ⟨m,hm,_⟩ := hc A le_rfl hab
    simp [e] at hm
  | succ n ih =>
    by_contra! big
    rw [pow_succ',← mul_assoc] at big
    obtain ⟨C,h₁,h₂⟩ := exists_between ((lt_div_iff₀ (pow_pos r n)).mpr big)
    have cf : C*(u/t)^n < B := (lt_div_iff₀ (pow_pos r n)).mp h₂
    have ra : 1 ≤ u/t := (le_div_iff₀ ht).mpr (by simpa using hu)
    obtain ⟨m,hm,hlo,hhi⟩ := hc A le_rfl hab
    have ha : A ≤ C := (le_mul_of_one_le_right hA.le ra).trans h₁.le
    have hC := hA.trans_le ha
    have hcb := (le_mul_of_one_le_right hC.le (one_le_pow₀ ra)).trans cf.le
    have ms : m < t*C := by
      rw [← mul_div_assoc] at h₁
      linarith [(div_lt_iff₀ ht).mp h₁]
    have he : Covers C B t u (M.erase m) := by
      intro L hl hL
      obtain ⟨q,hq,hq₁,hq₂⟩ := hc L (ha.trans hl) hL
      have mq := (ms.trans_le (mul_le_mul_of_nonneg_left hl ht.le)).trans_le hq₁
      exact ⟨q,Finset.mem_erase.mpr ⟨mq.ne',hq⟩,hq₁,hq₂⟩
    have size : (M.erase m).card ≤ n := by
      rw [Finset.card_erase_of_mem hm]
      omega
    exact (not_le.mpr cf (ih hC hcb he size))

theorem cover_criterion (ha : 0 < A) (hab : A ≤ B) (ht : 0 < t)
    (hu : t ≤ u) (hn : 0 < n) :
    (∃ M : Finset ℝ, M.card ≤ n ∧ (∀ m ∈ M, 0 ≤ m) ∧ Covers A B t u M) ↔
      B ≤ A*(u/t)^n := by
  constructor
  · rintro ⟨M,hm,_,hc⟩
    exact width_le ha ht hu hab hc hm
  intro h
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨M,hc,hm,hk⟩ := grid ha ht hu n
    exact ⟨M,hc,hm,fun L a b => hk L a (b.trans h)⟩

end Route
