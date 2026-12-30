import Missing.Main

/-! The numerical instance from the question. The heights are exact reals
and the index begins at zero. -/

noncomputable section
open Filter MeasureTheory Set Topology Real Paired
open scoped ContDiff

namespace Missing

def level (n : ℕ) : ℝ := 400 + 50 / 2^n
def heights := insert (400:ℝ) (range level)

theorem level_eq (n : ℕ) : level n = 400 + 50*(1/2)^n := by
  rw [level,div_pow,one_pow,mul_one_div]

theorem level_gt (n : ℕ) : 400 < level n := by
  rw [level]
  exact lt_add_of_pos_right _ (by positivity)

theorem level_limit : Tendsto level atTop (𝓝 400) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simpa only [funext level_eq,mul_zero,add_zero] using
    (h.const_mul 50).const_add 400

theorem height_first : IsLeast heights 400 := by
  refine ⟨mem_insert _ _,?_⟩
  rintro x (rfl|⟨n,rfl⟩)
  · exact le_rfl
  exact (level_gt n).le

theorem heights_in : heights ⊆ Ioo (0:ℝ) 800 := by
  rintro x (rfl|⟨n,rfl⟩)
  · norm_num
  have hb := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := n)
  exact ⟨by linarith [level_gt n],by rw [level_eq];linarith⟩

theorem heights_box : BoxZero heights := by
  classical
  intro k
  obtain ⟨B,hB⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).bddAbove_range
  refine ⟨200*B,?_⟩
  intro r hr h1
  have ht : Tendsto (fun n : ℕ => (50:ℝ)*(1/2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (50:ℝ)
  have hex : ∃ n : ℕ, 50*(1/2)^n ≤ r := (ht.eventually (ge_mem_nhds hr)).exists
  let N := Nat.find hex
  have hN : 50*(1/2)^N ≤ r := Nat.find_spec hex
  have hb : r ≤ 200*(1/2)^(N+1) := by
    rcases Nat.eq_zero_or_pos N with h|h
    · rw [h]; norm_num;linarith
    have hprev : ¬ 50*(1/2)^(N-1) ≤ r := Nat.find_min hex (by omega : N-1 < N)
    rw [show N+1 = N-1+2 by omega,pow_add]
    linarith
  let A := insert (400:ℝ) ((Finset.range N).image level)
  refine ⟨A,?_,?_⟩
  · have ha : A.card ≤ N+1 := by
      apply (Finset.card_insert_le _ _).trans
      exact Nat.add_le_add_right (Finset.card_image_le.trans (Finset.card_range N).le) 1
    have ha' : (A.card:ℝ) ≤ ((N+1:ℕ):ℝ) := by exact_mod_cast ha
    have hv : ((N+1:ℕ):ℝ)^k * (1/2)^(N+1) ≤ B := hB ⟨N+1,rfl⟩
    calc
      _ ≤ ((N+1:ℕ):ℝ)^k * (200*(1/2)^(N+1)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) ha' k) hb hr.le (by positivity)
      _ ≤ _ := by linarith only [hv]
  have h0 : (400:ℝ) ∈ A := Finset.mem_insert_self _ _
  rintro x (rfl|⟨n,rfl⟩)
  · exact ⟨_,h0,le_rfl,by linarith⟩
  rcases lt_or_ge n N with h|h
  · exact ⟨level n,Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨n,Finset.mem_range.mpr h,rfl⟩),le_rfl,by linarith⟩
  refine ⟨_,h0,(level_gt n).le,?_⟩
  rw [level_eq]
  have he := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h
  linarith

theorem absent : (400:ℝ) ∉ range level := by
  rintro ⟨n,hn⟩
  exact (level_gt n).ne' hn

theorem in_closure : (400:ℝ) ∈ closure (range level) :=
  mem_closure_of_tendsto level_limit (Eventually.of_forall fun n => ⟨n,rfl⟩)

/-- One survey. Exactly the halving sequence. Its missing limit is a
degenerate critical value of every compatible terrain. -/
theorem halving :
    ∃ μ : Measure ℝ, choices μ = range level ∧ 400 ∉ choices μ ∧
      ¬ IsClosed (choices μ) ∧
      ∀ f, LocalTerrain f → Measure.map f ground = μ →
        ∃ p ∈ Sard.inner, f p = 400 ∧ fderiv ℝ f p = 0 ∧
          ¬ (fderiv ℝ (fderiv ℝ f) p).IsInvertible := by
  have hn : heights.Nontrivial :=
    ⟨400,height_first.1,level 0,Or.inr ⟨0,rfl⟩,(level_gt _).ne⟩
  obtain ⟨μ,h⟩ := missing_minimum level_limit.isCompact_insert_range hn heights_in heights_box
  change choices μ = heights \ {sInf heights} at h
  rw [height_first.csInf_eq] at h
  have he : choices μ = range level := by
    rw [h,heights]
    ext x
    simp only [mem_diff,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨hx,hx'⟩
      exact hx.resolve_left hx'
    exact fun hx => ⟨Or.inr hx,fun h' => absent (h' ▸ hx)⟩
  have ha : (400:ℝ) ∉ choices μ := by rw [he];exact absent
  refine ⟨μ,he,ha,?_,?_⟩
  · intro hc
    exact ha (hc.closure_eq ▸ (show (400:ℝ) ∈ closure (choices μ) by rw [he]; exact in_closure))
  intro f hf hm
  apply mandatory_singular hf (by norm_num)
  rw [hm,diff_singleton_eq_self ha,he]
  exact in_closure

end Missing
