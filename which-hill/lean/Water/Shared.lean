import Water.SmallBill

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


open RootRidge (wiggle slide slide_in)
open scoped NNReal

theorem three_dials {D J : Prop} (h : J → D) :
    ∃ u ∈ Icc (98:ℝ) 99.4, u ≠ 99 ∧ answers (landscape u) True True D J := by
  have hh := Calibrate.certified.1
  by_cases hj : J
  · refine ⟨98.5,by norm_num,by norm_num,?_⟩
    have hd := h hj
    simp only [answers,continuous_case,finite_case,budget_case,together_case,hd,hj,iff_true,
      Set.mem_Ico,Set.mem_Ioc]
    constructor
    · norm_num
    exact ⟨by norm_num,by linarith [hh.1],by constructor <;> linarith [hh.1]⟩
  by_cases hd : D
  · refine ⟨98,by norm_num,by norm_num,?_⟩
    simp only [answers,continuous_case,finite_case,budget_case,together_case,hd,hj,iff_true,
      iff_false,Set.mem_Ico,Set.mem_Ioc]
    exact ⟨by norm_num,by norm_num,by linarith [hh.1],by norm_num⟩
  refine ⟨99.4,by norm_num,by norm_num,?_⟩
  simp only [answers,continuous_case,finite_case,budget_case,together_case,hd,hj,iff_true,
    iff_false,Set.mem_Ico,Set.mem_Ioc]
  exact ⟨by norm_num,by norm_num,by linarith [hh.2],fun h => by linarith [hh.2,h.2]⟩

theorem outside (r : ℝ) (ht : 0 < t) (ht' : 2*t < d^2) (hd : 0 < d)
    (hx : x ∉ Ioo (0:ℝ) d) : film t (actual r x) = reference (actual r x) := by
  have hr : reference (actual r x) = score r x := by
    rw [reference,SixCases.right le_rfl,Thread.still le_rfl]
    change raw 0 (Fare.flatten.map (Fare.flatten.map.symm (track r x))) = _
    rw [Homeomorph.apply_symm_apply];rfl
  rw [plays ht,hr]
  rcases le_or_gt x 0 with h|h
  · exact other_bank _ _ _ h
  have hh : d ≤ x := le_of_not_gt (fun h' => hx ⟨h,h'⟩)
  apply unchanged _ _ ht
  rw [slide,abs_of_pos h]
  nlinarith

variable (p : ℝ → Plane)

def usable (p : ℝ → Plane) : Prop :=
  Walk (fun x => (p x).1) (fun x => (p x).2) ∧ BoundedVariationOn p times ∧
  (∀ x ∈ times, 400 ≤ reference (p x)) ∧ Within (reference ∘ p) 400

def retained (p : ℝ → Plane) (t d : ℝ) : Prop :=
  (∀ x ∈ times, 400 ≤ film t (p x)) ∧
  (∃ c < 400+d, Within (film t ∘ p) c) ∧
  (∀ x ∉ Ioo (0:ℝ) d, film t (p x) = reference (p x))

theorem shared_route (hr : Start r) (hd : 0 < d) :
    ∃ b > (0:ℝ), ∀ t ∈ Ioo (0:ℝ) b, Movie.setting t ∈ Icc (98:ℝ) 99.4 →
      retained (actual r) t d := by
  obtain ⟨hw,⟨K,hK⟩,_,hc⟩ := hr.placed
  have hi : MapsTo (actual r) times frame := fun _ h => walk_in hw h
  obtain ⟨z,hz,he⟩ := stable hi hK hc hd
  refine ⟨min z (min (d^2/2) (min (r^2/2) (spare/16))),?_,fun t ht hu => ?_⟩
  · have hp := hr.range.1
    have hs := spare_pos
    positivity
  have hp := ht.1
  have hh := ht.2
  simp only [lt_min_iff] at hh
  refine ⟨?_,he _ ⟨hp,hh.1⟩,fun _ h => outside r hp (by linarith [hh.2.1]) hd h⟩
  rw [plays hp]
  exact fun _ h => hr.stays hp (by linarith [hh.2.2.1]) (by linarith [hh.2.2.2]) hu h


/-- There is a single known finite crossing. Even with a promise
that it remains dry and almost exactly within budget, each of the
three compatible answers survives every prescribed finite survey. -/
theorem three_remain :
    ∃ p : ℝ → Plane, usable p ∧
    ∀ (State Out : Type) (M : Instrument State Out) (s : State)
      (n k : ℕ) (A : Finset ℝ) (d : ℝ), 0 < d →
    ∀ D J : Prop, (J → D) ↔
      ∃ t ∈ Ioo (0:ℝ) d, film t ≠ reference ∧ faithful (film t) ∧
        Movie.near k d (film t) reference ∧
        (∀ x ∈ A, transect (film t) reference x) ∧ run M (film t) n s = run M reference n s ∧
        retained p t d ∧ answers (film t) True True D J := by
  obtain ⟨r,hr⟩ := has_start
  obtain ⟨hw,⟨K,hK⟩,hf,hc⟩ := hr.placed
  refine ⟨actual r,⟨hw,Thread.lip_to_bv hK,hf,hc⟩,?_⟩
  intro State Out M s n k A d hd D J
  constructor
  · intro h
    obtain ⟨B,hB⟩ := tested M n s
    obtain ⟨z,hz,he⟩ := whole_film.2.2.2 (A ∪ B) k d hd
    rw [initial] at he
    obtain ⟨b,hb,hi⟩ := shared_route hr hd
    obtain ⟨u,hu,hn,ha⟩ := three_dials h
    obtain ⟨t,ht,hx⟩ := all_settings (show u ∈ Icc (97:ℝ) 100 from
      ⟨by linarith [hu.1],by linarith [hu.2]⟩) (lt_min hb hz.1)
    obtain ⟨ht',hz'⟩ := lt_min_iff.mp ht.2
    obtain ⟨hj,hh⟩ := he t ⟨ht.1,hz'⟩
    have hm : Compass.index t = u := by rw [Compass.index,if_pos ht.1,hx]
    refine ⟨t,⟨ht.1,hz'.trans hz.2⟩,?_,only_time _,hj,
      fun x h => hh x (Finset.mem_union_left _ h),
      hB _ (fun x h => hh x (Finset.mem_union_right _ h)),hi _ ⟨ht.1,ht'⟩ (by rwa [hx]),?_⟩
    · rwa [Ne,reference_iff,hm]
    · rwa [classification,hm]
  rintro ⟨t,_,_,ht,_,_,_,_,ha⟩ hj
  exact ((SixCases.necessary ht.1 ha).2.2 hj).2

/-- Some stop on the common walk must differ, even when every
designated sample missed the variation. -/
theorem somewhere {p : ℝ → Plane} (h : usable p) (ht : film t ≠ reference) :
    ∃ x ∈ times, film t (p x) ≠ reference (p x) := by
  by_contra! hh
  have hw := h.1
  rw [← initial] at ht hh
  have he := (on_foot (t := 0) (s := t) hw
    (fun x hx => by rw [initial];exact h.2.2.1 x hx) (fun x hx => (hh x hx).symm)).1
  have hz : Compass.index 0 = 99 := by simp [Compass.index]
  rw [initial] at ht
  exact ht (stationary (he.symm.trans hz))

end Water.Track
