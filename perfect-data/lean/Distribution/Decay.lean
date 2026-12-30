import Distribution.Rows

open Set Filter Topology Metric
noncomputable section
namespace Distribution

/-- Bounded at every polynomial weight. -/
def Rapid (N : ℕ → ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, ∃ J : ℕ, ∀ m, |u m| * (N m:ℝ)^d ≤ (J:ℝ)

theorem rapid_upper {S : Set ℝ} (N : ℕ → ℕ) {a : ℕ → ℝ → ℝ}
    (h : ∀ m, Continuous (a m))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, t ∈ S ↔ Rapid N (fun m => a m t)) : Fsd S := by
  let C (d j : ℕ) := ⋂ m, {t | |a m t| * (N m:ℝ)^d ≤ (j:ℝ)}
  refine ⟨C,fun d j => isClosed_iInter (fun m =>
    isClosed_le ((h m).abs.mul continuous_const) continuous_const),?_,?_⟩
  · intro d i j hij t ht
    exact mem_iInter.mpr (fun m => (show |a m t| * (N m:ℝ)^d ≤ (i:ℝ) from
      mem_iInter.mp ht m).trans (by exact_mod_cast hij))
  intro t ht
  simpa only [C,mem_iInter,mem_setOf_eq,Rapid] using hs t ht

private theorem choose_pulses {w : ℕ → ℝ → ℝ} (hw : ∀ m, Continuous (w m)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ m, 2^(m+4) < N m) ∧
      ∃ b : ℕ → ℂ → ℂ, ∀ m, Pulse (w m) m (N m) (b m) := by
  choose F hF B hB using fun m R => entire_pulse (hw m) m (max (2^(m+4)) R)
  let N : ℕ → ℕ := Nat.rec (F 0 0) (fun m z => F (m+1) z)
  let R : ℕ → ℕ := Nat.rec 0 (fun m _ => N m)
  have eq (m : ℕ) : N m = F m (R m) := by cases m <;> rfl
  refine ⟨N, strictMono_nat_of_lt_succ (fun m =>
    (le_max_right _ (N m)).trans_lt (hF (m+1) (N m))),fun m => ?_,fun m => B m (R m),
      fun m => ?_⟩
  · rw [eq]
    exact (le_max_left _ _).trans_lt (hF _ _)
  rw [eq]
  exact hB _ _

/-- The row test at a valid parameter leaves only finitely many
exceptions at each derivative order. -/
private theorem accepted {w : ℕ → ℝ → ℝ} {t : ℝ} {N : ℕ → ℕ}
    {b : ℕ → ℂ → ℂ} (r : ℕ) (ht : t ∈ Icc (0:ℝ) 1)
    (hN : ∀ m, 2^(m+4) < N m)
    (hb : ∀ m, Pulse (w m) m (N m) (b m))
    (good : ∀ n, {m | row m = n ∧ w m t ∈ Ioo (0:ℝ) 4}.Finite) :
    Rapid N (fun m => (b m t).re / (N m:ℝ)^(r + row m + 1)) := by
  intro d
  let u (m : ℕ) := (b m t).re / (N m:ℝ)^(r + row m + 1)
  let E := Iio d ∪ (⋃ n ∈ Iio d, {m | row m = n ∧ w m t ∈ Ioo (0:ℝ) 4})
  have fin : E.Finite := (finite_Iio _).union ((finite_Iio _).biUnion (fun n _ => good n))
  obtain ⟨K,hK⟩ := (fin.image (fun m => |u m| * (N m:ℝ)^d)).bddAbove
  obtain ⟨J,hJ⟩ := exists_nat_gt (max K 1)
  refine ⟨J,fun m => ?_⟩
  by_cases hm : m ∈ E
  · exact (hK (mem_image_of_mem _ hm)).trans ((le_max_left _ _).trans hJ.le)
  have hd : d ≤ m := not_lt.mp (fun h => hm (Or.inl h))
  have h1 : 1 ≤ (N m:ℝ) := by
    exact_mod_cast (show 1 ≤ N m from (Nat.one_le_iff_ne_zero.mpr
      (by positivity : (2:ℕ)^(m+4) ≠ 0)).trans (hN m).le)
  have h0 : 0 < (N m:ℝ) := zero_lt_one.trans_le h1
  have hpos := ((hb m).unit t).1
  apply le_trans _ ((le_max_right K (1:ℝ)).trans hJ.le)
  rw [abs_of_nonneg (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  by_cases hr : d ≤ row m
  · exact (mul_le_of_le_one_left (by positivity) ((hb m).unit t).2).trans
      (pow_le_pow_right₀ h1 (by omega))
  have hout : w m t ∉ Ioo (0:ℝ) 4 :=
    fun h => hm (Or.inr (mem_iUnion₂.mpr ⟨row m,lt_of_not_ge hr,rfl,h⟩))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hd) hpos).trans
    (((hb m).offBand t ht hout).trans (one_le_pow₀ h1))

/-- At a failed row, the next polynomial weight is unbounded. -/
private theorem rejected {w : ℕ → ℝ → ℝ} {t : ℝ} {N : ℕ → ℕ}
    {b : ℕ → ℂ → ℂ} (r : ℕ) (ht : t ∈ Icc (0:ℝ) 1)
    (hN : StrictMono N) (hb : ∀ m, Pulse (w m) m (N m) (b m))
    (bad : ∃ n, ∀ M : ℕ, ∃ m ≥ M, row m = n ∧ w m t ∈ Icc (1:ℝ) 2) :
    ¬ Rapid N (fun m => (b m t).re / (N m:ℝ)^(r + row m + 1)) := by
  intro hr
  obtain ⟨n,hn⟩ := bad
  obtain ⟨J,hJ⟩ := hr (r+n+1+1)
  obtain ⟨M,hM⟩ := exists_nat_gt ((J:ℝ) / Real.exp (-1))
  obtain ⟨m,hm,he,hx⟩ := hn M
  have hlt := hM.trans_le (show (M:ℝ) ≤ N m by exact_mod_cast hm.trans (hN.id_le m))
  have hf : (J:ℝ) < (N m:ℝ) * Real.exp (-1) := (div_lt_iff₀ (Real.exp_pos _)).mp hlt
  have hpos : 0 < (N m:ℝ) := (by positivity : (0:ℝ) ≤ (J:ℝ) / Real.exp (-1)).trans_lt hlt
  have ha := (hb m).onBand t ht hx
  have hbound := hJ m
  dsimp only at hbound
  rw [he,abs_of_nonneg (div_nonneg ((hb m).unit t).1 (by positivity)),
    pow_succ _ (r+n+1), ← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_comm] at hbound
  exact (not_le_of_gt hf) ((mul_le_mul_of_nonneg_left ha hpos.le).trans hbound)

/-- The heat factor is applied later. An entire amplitude has controlled
growth on the disc indexed by m and is uniformly small on the real line. -/
structure Modes (r : ℕ) (N : ℕ → ℕ) (a : ℕ → ℂ → ℂ) : Prop where
  inc : StrictMono N
  size : ∀ m, 2^(m+4) < N m
  entire : ∀ m, Differentiable ℂ (a m)
  disc : ∀ (m : ℕ) (z : ℂ), ‖z‖ ≤ (m:ℝ) → ‖a m z‖ ≤ Real.exp (N m)
  realVal : ∀ m (t : ℝ), ((a m t).re:ℂ) = a m t
  small : ∀ m (t : ℝ), (a m t).re ∈ Icc (0:ℝ) (1 / (N m:ℝ)^(r+1))

theorem spectral_realisation {S : Set ℝ} (h : Fsd S) (r : ℕ) :
    ∃ N a, Modes r N a ∧
      ∀ t ∈ Icc (0:ℝ) 1, t ∈ S ↔ Rapid N (fun m => (a m t).re) := by
  obtain ⟨w,hw,ht⟩ := row_tests h
  obtain ⟨N,hN,hsize,b,hb⟩ := choose_pulses hw
  let e (m : ℕ) := r + row m + 1
  let a (m : ℕ) (z : ℂ) := b m z / ((N m:ℝ):ℂ)^(e m)
  have he (m : ℕ) (t : ℝ) :
      a m t = (((b m t).re / (N m:ℝ)^(e m):ℝ):ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_pow,(hb m).realVal]
  have hre (m : ℕ) (t : ℝ) : (a m t).re = (b m t).re / (N m:ℝ)^(r + row m + 1) := by
    rw [he,Complex.ofReal_re]
  have h1 (m : ℕ) : 1 ≤ (N m:ℝ) := by
    exact_mod_cast ((one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := m+4)).trans (hsize m).le)
  refine ⟨N,a,⟨hN,hsize,fun m => (hb m).entire.div_const _,?_,?_,?_⟩,?_⟩
  · intro m z hz
    have hd : 1 ≤ ‖((N m:ℝ):ℂ)^(e m)‖ := by
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact one_le_pow₀ (h1 m)
    unfold a
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hd).trans ((hb m).disc z hz)
  · intro m t
    rw [he,Complex.ofReal_re]
  · intro m t
    rw [hre]
    have hn : 0 < (N m:ℝ) := lt_of_lt_of_le zero_lt_one (h1 m)
    refine ⟨div_nonneg ((hb m).unit t).1 (by positivity),?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_of_le_one_left (by positivity) ((hb m).unit t).2).trans
      (pow_le_pow_right₀ (h1 m) (by omega))
  intro t hti
  simp only [hre]
  exact ⟨fun hy => accepted r hti hsize hb ((ht _ hti).1 hy),
    fun hv => by_contra (fun hn => rejected r hti hN hb ((ht _ hti).2 hn) hv)⟩

end Distribution
