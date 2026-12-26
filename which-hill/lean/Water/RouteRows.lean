import Water.SecondStop

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! Convert a pair of theoretical rows into actual positions
of the same walk. Only the common known coordinate change is
undone. The terrain is not used to locate the visits. -/

variable {s : ℝ} {X Y : ℝ → ℝ} {p : Plane}

theorem visits (hw : Walk X Y) : ∃ T P : ℝ → ℝ, ∃ c : ℝ, Tendsto P atTop (𝓝 c) ∧
    ∀ k : ℝ, 128 ≤ k → T k ∈ times ∧ Fare.flatten.map (X (T k), Y (T k)) = (P k,k⁻¹) := by
  have hm := Fare.flatten.walk hw
  obtain ⟨a,ha,ha',h₀,hp⟩ := Echo.leave hm
  obtain ⟨T,ht,_,hz,hT⟩ := Echo.select_rows hm ha ha' h₀ hp
  have hin (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) : T y ∈ times :=
    ⟨ha.1.trans (ht hy).1,(ht hy).2⟩
  have hT' : Tendsto T (𝓝[>] 0) (𝓝[times] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT,(show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0:ℝ) 1
      from Ioc_mem_nhdsGT zero_lt_one).mono hin⟩
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
  refine ⟨fun k => T k⁻¹,_,_,((hm.1 a ha).tendsto.comp hT').comp hi,fun k hk => ?_⟩
  have hb : k⁻¹ ∈ Ioc (0:ℝ) 1 := ⟨inv_pos.mpr (by linarith),inv_le_one_of_one_le₀ (by linarith)⟩
  exact ⟨hin _ hb,Prod.ext rfl (hz _ hb)⟩

theorem raw_core (ht : 0 < t) (hy : y ≤ t) :
    ∃ A : RowLaw, film t = A.terrain ∧ A.centre y = location (Compass.index t) y := by
  rw [plays ht,Compass.index,if_pos ht]
  rcases le_total (Movie.setting t) 99 with hm|hm
  · refine ⟨firstLaw t (Movie.setting t),first_desc _ hm,?_⟩
    change RootRidge.centre _ _ = _
    rw [inside ht hy,early hm]
  · refine ⟨secondLaw t (Movie.setting t),second_desc _ hm,?_⟩
    change Thread.centre _ _ = _
    rw [inside ht hy,late hm]

theorem same_reading (hd : 0 < d) (hk : max 128 d⁻¹ < k)
    (hp : Fare.flatten.map p = (x,k⁻¹)) (ht : d < t) (hs : d < s)
    (hw : 400 ≤ film t p) (he : film t p = film s p) :
    unequal (Compass.index t) (Compass.index s) k →
      2*x = total (Compass.index t) (Compass.index s) k := by
  obtain ⟨hb,hf⟩ := max_lt_iff.mp hk
  have hg : k⁻¹ ≤ d :=
    (inv_le_comm₀ (by linarith) hd).mpr hf.le
  have hi : k⁻¹ ∈ Ioc (0:ℝ) (1/128) :=
    ⟨inv_pos.mpr (by linarith),by rw [one_div];exact inv_anti₀ (by norm_num) hb.le⟩
  obtain ⟨A,ha,h₁⟩ := raw_core (hd.trans ht) (hg.trans ht.le)
  obtain ⟨B,hb',h₂⟩ := raw_core (hd.trans hs) (hg.trans hs.le)
  rw [ha] at hw he
  rw [hb'] at he
  change 400 ≤ A.bank (Fare.flatten.map p) at hw
  change A.bank (Fare.flatten.map p) = B.bank (Fare.flatten.map p) at he
  rw [hp] at hw he
  rw [unequal,total,← h₁,← h₂]
  exact mirror A B hi hw he


def shortlist (d : ℝ) (p : Plane) (z : ℝ) : Set ℝ :=
  {u | ∃ t > d, Compass.index t = u ∧ 400 ≤ film t p ∧ film t p = z}

theorem shortlist_finite (hd : 0 < d) (hk : max 128 d⁻¹ < k)
    (hp : Fare.flatten.map p = (x,k⁻¹)) (z : ℝ)
    (hf : ∀ a : ℝ, {u | u ∈ Icc (97:ℝ) 100 ∧ location u k⁻¹ = a}.Finite) :
    (shortlist d p z).Finite := by
  rcases (shortlist d p z).eq_empty_or_nonempty with h|⟨_,s,hs,_,_,he⟩
  · rw [h];exact finite_empty
  let b := location (Compass.index s) k⁻¹
  refine ((hf b).union (hf (2*x-b))).subset ?_
  rintro _ ⟨t,ht,rfl,hw,ht'⟩
  by_cases hn : location (Compass.index t) k⁻¹ = b
  · exact Or.inl ⟨index_range t,hn⟩
  have hh : 2*x = location (Compass.index t) k⁻¹ + b :=
    same_reading hd hk hp ht hs hw (ht'.trans he.symm) hn
  exact Or.inr ⟨index_range t,by linarith⟩

end Water.Track
