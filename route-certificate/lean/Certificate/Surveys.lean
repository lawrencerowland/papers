import Certificate.Rulers

noncomputable section
open Set TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
open Detours.Descent (Account)
namespace Route

variable {N : Ruler} {f h : Plane → ℝ} {a b c d r s α L R K M q δ : ℝ}

open Rulers
variable {H : Ruler} {x y : Pair}

/-- f is fixed. The planner uses h, which may change as the survey improves.
Once it accepts, the walk works on every terrain compatible with h. -/
def SurveyWorks (N : Ruler) (f : Plane → ℝ) (b M R α : ℝ) :=
  ∀ h, Admissible h → Drift N f h (2*α) → Settled (routes N h) b α M R

def StableSurveys (N : Ruler) (f : Plane → ℝ) (b M : ℝ) :=
  ∀ R > 1, ∃ δ > 0, ∀ α ∈ Ioc (0:ℝ) δ, SurveyWorks N f b M R α

theorem drift_self (N : Ruler) (f : Plane → ℝ) {s : ℝ} (hs : 0 ≤ s) : Drift N f f s := by
  refine ⟨hs,fun x _ y _ => ?_⟩
  rw [sub_self,sub_self,sub_zero,abs_zero]
  exact mul_nonneg hs ((abs_nonneg _).trans (N.horiz _ _))

theorem self_works (hf : Admissible f) (h : StableSurveys N f b M) :
    Reliable N f b M := by
  intro R hr
  obtain ⟨δ,hd,he⟩ := h R hr
  exact ⟨δ,hd,fun α ha => he _ ha f hf (drift_self N f (by linarith [ha.1]))⟩

theorem survey_brackets (hf : Admissible f) (hm : fitsR N f M b)
    (hr : 0 < R) (h₁ : fitsR N f q c) (h₂ : ¬fitsR N f (q/R) a)
    (ha : 0 < α) (h₃ : c+2*α*q ≤ b) (h₄ : b+2*α*M ≤ a) :
    SurveyWorks N f b M R α := by
  intro h hh e
  have ec := calibrated hf hh e
  obtain ⟨z,_,hz,_⟩ := readings_exist N hh b M R ha
  let L := cost (hinge (1/α) (b+α*M)) z
  have hL : L ≤ M :=
    opening_le ha hz.quote (y:=(M,b+2*α*M/2)) (fit_error ec hm) le_rfl
      (by simp only [Possible];linarith)
  refine ⟨L,hz.quote,hL,(q,c+2*α*q/2),fit_error ec h₁,?_,?_⟩
  · change q ≤ R*L
    rw [← div_le_iff₀' hr]
    by_contra! hn
    obtain ⟨hd,hc⟩ := opening_control (z:=z) (b:=b) (M:=M) (L:=L) ha rfl
    apply h₂
    apply wait_until (fit_error ec.symm hz.1) (hd.trans hn.le)
    linarith [mul_le_mul_of_nonneg_left hL ha.le]
  simp only [Safe]
  linarith

theorem Regular.uniform_nearby (hf : Admissible f) (reg : Regular H f b)
    (hm : fitsR H f M b) (hr : 1 < r) (hr' : r*r < R) :
    ∃ δ > 0, ∀ N : Ruler, Below H N r → Below N H r → fitsR N f M b →
      ∀ α ∈ Ioc (0:ℝ) δ, SurveyWorks N f b M R α := by
  obtain ⟨d,hd⟩ := attained hf.smooth.continuous hm
  have hp : 0 < d := by linarith [(minimum H hd.1).1]
  have hp' : 0 < M := by linarith [(minimum H hm).1]
  have h₀ : 0 < r := by linarith
  have hR : 0 < R := by linarith [mul_pos h₀ h₀]
  obtain ⟨q,hq,hq'⟩ := exists_between ((lt_div_iff₀' (mul_pos h₀ h₀)).mpr
    (mul_lt_mul_of_pos_right hr' hp))
  obtain ⟨c,hc,hu⟩ := reg _ hd q hq
  have he : r*(r*q/R) < d := by
    rw [← mul_div_assoc,div_lt_iff₀' hR,← mul_assoc]
    exact (lt_div_iff₀' (mul_pos h₀ h₀)).mp hq'
  obtain ⟨a,ha,hh⟩ := upper_gap hf.smooth.continuous hd he
  have hpq := hp.trans hq
  refine ⟨min ((b-c)/(2*(r*q))) ((a-b)/(2*M)),lt_min
    (div_pos (sub_pos.mpr hc) (by positivity)) (div_pos (sub_pos.mpr ha) (by positivity)),?_⟩
  rintro N j k hN α ⟨ha',ht⟩
  obtain ⟨u,v⟩ := le_min_iff.mp ht
  exact survey_brackets hf hN hR (retime k h₀ hu) (fun h => hh (retime j h₀ h)) ha'
    (by linarith [(le_div_iff₀ (by positivity : 0 < 2*(r*q))).mp u])
    (by linarith [(le_div_iff₀ (by positivity : 0 < 2*M)).mp v])

theorem distortion_exists (h : 1 < R) : ∃ r : ℝ, 1 < r ∧ r*r < R := by
  have he : 1 < Real.sqrt R := by simpa using Real.sqrt_lt_sqrt zero_le_one h
  obtain ⟨r,hr,hv⟩ := exists_between he
  exact ⟨r,hr,(mul_self_lt_mul_self (by linarith : 0 ≤ r) hv).trans_eq
    (Real.mul_self_sqrt (by linarith))⟩

theorem survey_criterion (hf : Admissible f) (hm : fitsR N f M b) :
    Regular N f b ↔ StableSurveys N f b M := by
  refine ⟨?_,fun h => (jump_criterion hf hm).1.mpr (self_works hf h)⟩
  intro h R hr
  obtain ⟨r,he,he'⟩ := distortion_exists hr
  obtain ⟨δ,hd,hδ⟩ := h.uniform_nearby hf hm he he'
  have hs : Below N N r := fun u v =>
    le_mul_of_one_le_left ((abs_nonneg _).trans (N.horiz _ _)) he.le
  exact ⟨δ,hd,hδ N hs hs hm⟩

end Route
