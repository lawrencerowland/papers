import Water.Midpoints

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


variable {s : ℝ} {X Y : ℝ → ℝ}

theorem raw_frame (t : ℝ) :
    ∃ A : RowLaw, film t = A.terrain ∧
      ∀ᶠ y in 𝓝[>] (0:ℝ), A.centre y = location (Compass.index t) y := by
  rcases le_or_gt t 0 with h|h
  · obtain ⟨A,hA,hc⟩ := Compass.format 99
    rw [opening h,Compass.index,if_neg h.not_gt]
    exact ⟨A,hA,Eventually.of_forall fun y => (congrFun hc y).symm⟩
  rw [plays h,Compass.index,if_pos h]
  rcases le_total (Movie.setting t) 99 with hm|hm
  · refine ⟨firstLaw t (Movie.setting t),first_desc _ hm,?_⟩
    filter_upwards [Ioo_mem_nhdsGT h] with y hy
    change RootRidge.centre _ _ = _
    rw [inside h hy.2.le,early hm]
  · refine ⟨secondLaw t (Movie.setting t),second_desc _ hm,?_⟩
    filter_upwards [Ioo_mem_nhdsGT h] with y hy
    change Thread.centre _ _ = _
    rw [inside h hy.2.le,late hm]

theorem observe_exit (A B : RowLaw) (hw : Walk X Y)
    (hd : ∀ r ∈ times, 400 ≤ A.bank (X r,Y r))
    (he : ∀ r ∈ times, A.bank (X r,Y r) = B.bank (X r,Y r)) :
    ∃ P : ℝ → ℝ, ∃ c : ℝ, Tendsto P (𝓝[>] 0) (𝓝 c) ∧
      ∀ᶠ y in 𝓝[>] (0:ℝ), A.centre y ≠ B.centre y →
        2*P y = A.centre y + B.centre y := by
  obtain ⟨a,ha,ha',h₀,hp⟩ := Echo.leave hw
  obtain ⟨T,ht,_,hz,hT⟩ := Echo.select_rows hw ha ha' h₀ hp
  have hin (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) : T y ∈ times :=
    ⟨ha.1.trans (ht hy).1,(ht hy).2⟩
  have hT' : Tendsto T (𝓝[>] 0) (𝓝[times] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT,(show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0:ℝ) 1
      from Ioc_mem_nhdsGT zero_lt_one).mono hin⟩
  refine ⟨X ∘ T,X a,(hw.1 a ha).tendsto.comp hT',?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/128)] with y hy
  have hh : y ∈ Ioc (0:ℝ) 1 := ⟨hy.1,by linarith [hy.2]⟩
  have hd' := hd _ (hin _ hh)
  have he' := he _ (hin _ hh)
  rw [hz _ hh] at hd' he'
  exact mirror A B hy hd' he'

/-- The complete profile on any successful dry walk determines the
dial among all frames of the film. No guess of the crossing point,
smoothness or bound on the length of the walk is needed. -/
theorem on_foot (hw : Walk X Y)
    (hd : ∀ r ∈ times, 400 ≤ film t (X r,Y r))
    (he : ∀ r ∈ times, film t (X r,Y r) = film s (X r,Y r)) :
    Compass.index t = Compass.index s ∧
    ∀ C F D J : Prop, answers (film t) C F D J ↔ answers (film s) C F D J := by
  have main : Compass.index t = Compass.index s := by
    obtain ⟨A,hA,ht⟩ := raw_frame t
    obtain ⟨B,hB,hs⟩ := raw_frame s
    rw [hA] at hd he
    rw [hB] at he
    obtain ⟨P,c,hp,hr⟩ := observe_exit A B (Fare.flatten.walk hw) hd he
    have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
    refine no_limit (index_range t) (index_range s) (hp.comp hi) ?_
    filter_upwards [hi.eventually ht,hi.eventually hs,hi.eventually hr] with k ht' hs' hr'
    change A.centre k⁻¹ = _ at ht'
    change B.centre k⁻¹ = _ at hs'
    rw [unequal,total,← ht',← hs']
    exact hr'
  refine ⟨main,fun C F D J => ?_⟩
  rw [classification,classification,main]

end Water.Track
