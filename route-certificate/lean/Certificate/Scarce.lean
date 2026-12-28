import Certificate.Surveys

noncomputable section
open Set TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
open Detours.Descent (Account)
namespace Route

variable {N : Ruler} {f h : Plane → ℝ} {a b c d r s α L R K M q δ : ℝ}

open Rulers

def critical (N : Ruler) (f : Plane → ℝ) (q : ℚ) :=
  sInf {c | fitsR N f (q:ℝ) c}

theorem obstruction (h : ¬Regular N f b) : b ∈ Set.range (critical N f) := by
  unfold Regular at h
  push Not at h
  obtain ⟨d,hshort,q,hq,hn⟩ := h
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hq
  refine ⟨t,?_⟩
  have h₁ : fitsR N f (t:ℝ) b := wait_until hshort.1 ht.le le_rfl
  have h₂ (c) (hc : fitsR N f (t:ℝ) c) : b ≤ c :=
    le_of_not_gt (fun hv => hn c hv (wait_until hc ht'.le le_rfl))
  exact le_antisymm (csInf_le (show BddBelow {c | fitsR N f (t:ℝ) c} from
    ⟨b,h₂⟩) h₁) (le_csInf ⟨_,h₁⟩ h₂)

theorem few (N : Ruler) (f : Plane → ℝ) :
    {b | ¬Regular N f b}.Countable :=
  (Set.countable_range (critical N f)).mono (fun _ hb => obstruction hb)

/-- One set of exceptional climb limits for all rulers and all targets. -/
def exceptional (f : Plane → ℝ) : Set ℝ :=
  ⋃ (n : ℕ) (i : Code n), Set.range (critical (rep n i) f)

theorem countable_exceptional (f : Plane → ℝ) : (exceptional f).Countable :=
  Set.countable_iUnion (fun _ => Set.countable_iUnion (fun _ => Set.countable_range _))

theorem regular_rep (h : b ∉ exceptional f) (n : ℕ) (i : Code n) :
    Regular (rep n i) f b := by
  by_contra bad
  exact h (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨i,obstruction bad⟩⟩)

theorem uniform_survey (hf : Admissible f) (hb : b ∉ exceptional f)
    (hm : ∀ N, fitsR N f M b) (hr : 1 < R) :
    ∃ δ > 0, ∀ N, ∀ α ∈ Ioc (0:ℝ) δ, SurveyWorks N f b M R α := by
  classical
  obtain ⟨r,h₁,h₂⟩ := distortion_exists hr
  obtain ⟨n,hn⟩ := exists_nat_gt (3/(r-1))
  have he := ((div_lt_iff₀ (sub_pos.mpr h₁)).mp hn).le
  have h : ∀ i : Code n, ∃ δ > 0, ∀ N, Below (rep n i) N r → Below N (rep n i) r →
      fitsR N f M b → ∀ α ∈ Ioc (0:ℝ) δ, SurveyWorks N f b M R α :=
    fun i => (regular_rep hb n i).uniform_nearby hf (hm _) h₁ h₂
  choose δ hd hh using h
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ δ
    ⟨code euclidean n,Finset.mem_univ _⟩
  refine ⟨δ i,hd i,?_⟩
  rintro N α ⟨ha,hu⟩
  have eq := match_code N n
  exact hh _ N (comparable eq he) (comparable eq.symm he) (hm N) α
    ⟨ha,hu.trans (hmin _ (Finset.mem_univ _))⟩

theorem almost_all (hf : Admissible f) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ b ∉ E, ∀ (H : Ruler) (d : ℝ), fitsR H f d b →
      ∀ R > 1, ∃ δ > 0, ∀ N, ∀ α ∈ Ioc (0:ℝ) δ, SurveyWorks N f b (2*d) R α := by
  refine ⟨exceptional f,countable_exceptional f,?_⟩
  intro b hb H d hd R hr
  exact uniform_survey hf hb (fun N => from_coord N (to_coord hd)) hr

theorem all_regular (hf : Admissible f) (hb : b ∉ exceptional f) (N : Ruler) :
    Regular N f b := by
  intro d hd
  have hm : ∀ H, fitsR H f (2*d) b := fun H => from_coord H (to_coord hd.1)
  have h : StableSurveys N f b (2*d) := by
    intro R hr
    obtain ⟨δ,hδ,hu⟩ := uniform_survey hf hb hm hr
    exact ⟨δ,hδ,hu N⟩
  exact (survey_criterion hf (hm N)).mpr h d hd

end Route
