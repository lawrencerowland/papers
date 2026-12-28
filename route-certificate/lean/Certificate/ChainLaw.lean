import Certificate.Chains
import Certificate.Value

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Route.Design

variable {ι : Type} {S E : Finset ι} {i j : ι}
variable {d l u w a : ι → ℝ} {M R b z : ℝ}

theorem cover_by_chain (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i)
    (hw : ∀ i ∈ S, 0 ≤ w i) (M : ℝ) (l : ι → ℝ) :
    ∃ P, spaced S d R M P ∧ volume.real (risk S d l (raised l w) M R) ≤ mass w P := by
  suffices ∀ n : ℕ, ∀ v : ℝ, (pool S d v R).card ≤ n →
      ∃ P, spaced S d R v P ∧ volume.real (risk S d l (raised l w) v R) ≤ mass w P from
    this _ M le_rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    have he : ¬(pool S d v R).Nonempty := fun h => not_lt.mpr hv (Finset.card_pos.mpr h)
    exact ⟨[],trivial,by rw [empty_pool he];simp [mass]⟩
  | succ n ih =>
    intro v hv
    by_cases he : (pool S d v R).Nonempty
    · obtain ⟨i,hi,hl⟩ := Finset.exists_min_image _ l he
      obtain ⟨hs,ht⟩ := in_pool.mp hi
      obtain ⟨P,hP,hh⟩ := ih (d i) (Nat.le_of_lt_succ ((fewer hr hd hi).trans_le hv))
      have fin := finite_risk hr hd l (raised l w) (d i)
      have he' : volume (Ico (l i) (raised l w i)) < ⊤ := by
        rw [Real.volume_Ico];exact ENNReal.ofReal_lt_top
      refine ⟨i::P,⟨hs,ht,hP⟩,(measureReal_mono (peel hi hl (raised l w))
        (measure_union_lt_top he' fin.lt_top).ne).trans
        ((measureReal_union_le _ _).trans (add_le_add ?_ hh))⟩
      rw [raised,Real.volume_real_Ico_of_le (by linarith [hw i hs])]
      linarith
    exact ⟨[],trivial,by rw [empty_pool he];simp [mass]⟩

/-- Put the uncertain climb intervals end to end in chain order. Everything
else is high enough to be irrelevant over the entire interval. -/
theorem fill_chain {P : List ι} (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i) (hw : ∀ i ∈ S, 0 ≤ w i) (hp : spaced S d R M P)
    (hz : 400 ≤ z) : ∃ l : ι → ℝ, (∀ j, z ≤ l j) ∧
      Ico z (z+mass w P) ⊆ risk S d l (raised l w) M R := by
  classical
  induction P generalizing M z with
  | nil =>
    refine ⟨fun _ => z,fun _ => le_rfl,?_⟩
    simp [mass]
  | cons i P ih =>
    obtain ⟨hi,hm,hh⟩ := hp
    obtain ⟨g,hg,hu⟩ := ih hh (show 400 ≤ z+w i by linarith [hw _ hi])
    let l := Function.update g i z
    have h0 : l i = z := Function.update_self _ _ _
    have h1 (j) (hj : j ≠ i) : l j = g j := Function.update_of_ne hj _ _
    refine ⟨l,fun j => ?_,?_⟩
    · by_cases h : j = i
      · rw [h,h0]
      rw [h1 j h]
      linarith [hg j,hw _ hi]
    intro b hb
    have hc : b < z+(w i + mass w P) := hb.2
    rcases lt_or_ge b (z+w i) with hb'|hb'
    · apply risk_iff.mpr
      refine ⟨i,hi,hz.trans hb.1,h0.le.trans hb.1,hm,?_⟩
      intro j hj _
      by_cases h : j = i
      · rwa [h,raised,h0]
      rw [raised,h1 _ h]
      linarith [hg j,hw _ hj]
    obtain ⟨j,hj,hb₀,hl,hm',hs⟩ := risk_iff.mp (hu (show b ∈ Ico (z+w i) (z+w i+mass w P)
      from ⟨hb',by linarith⟩))
    have hi' : d i < M := (le_mul_of_one_le_left (hd _ hi).le hr).trans_lt hm
    have hji : j ≠ i := by
      intro h
      subst j
      exact not_lt.mpr (le_mul_of_one_le_left (hd _ hi).le hr) hm'
    refine risk_iff.mpr ⟨j,hj,hb₀,(h1 j hji).le.trans hl,hm'.trans hi',?_⟩
    intro x hx he
    have hn : x ≠ i := by intro h;subst x;linarith
    rw [raised,h1 _ hn]
    exact hs _ hx he

def widths (S : Finset ι) (d w : ι → ℝ) (M R : ℝ) :=
  {v | ∃ l, (∀ i ∈ S, 400 ≤ l i) ∧ volume.real (risk S d l (raised l w) M R) = v}

/-- Exact maximum over all lower endpoints with fixed lengths and
fixed uncertainty widths, with no restriction to equal error rates. -/
theorem chain_law (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i)
    (hw : ∀ i ∈ S, 0 ≤ w i) (M : ℝ) :
    ∃ P, spaced S d R M P ∧ (∀ Q, spaced S d R M Q → mass w Q ≤ mass w P) ∧
      IsGreatest (widths S d w M R) (mass w P) := by
  obtain ⟨P,hp,hm⟩ := maximizer hr hd hw M
  have upper (l) : volume.real (risk S d l (raised l w) M R) ≤ mass w P := by
    obtain ⟨Q,hq,he⟩ := cover_by_chain hr hd hw M l
    exact he.trans (hm Q hq)
  obtain ⟨l,hl,h⟩ := fill_chain hr hd hw hp (by norm_num : (400:ℝ) ≤ 400)
  have hh := measureReal_mono h (finite_risk hr hd _ _ _)
  rw [Real.volume_real_Ico] at hh
  refine ⟨P,hp,hm,⟨l,fun i _ => hl i,le_antisymm (upper l)
    (by linarith [le_max_left (400 + mass w P - 400) 0])⟩,?_⟩
  rintro _ ⟨v,_,rfl⟩
  exact upper v

end Route.Design
