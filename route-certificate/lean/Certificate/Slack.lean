import Certificate.Horizon
import Certificate.Terrain
import Climb.Recover

noncomputable section
open Set TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
open Detours.Descent (Account)
namespace Route

variable {N : Ruler} {f h : Plane → ℝ} {a b c d r s α L R K M q δ : ℝ}

variable {x y : Pair}

/-- No improvement in the infimal duration upon allowing equality at b. -/
def Regular (N : Ruler) (f : Plane → ℝ) (b : ℝ) :=
  ∀ d, shortestR N f b d → ∀ q > d, ∃ c < b, fitsR N f q c

def Reliable (N : Ruler) (f : Plane → ℝ) (b M : ℝ) :=
  ∀ R > 1, ∃ δ > 0, ∀ α ∈ Ioc (0:ℝ) δ, Settled (routes N f) b α M R

def CanApproximate (N : Ruler) (f : Plane → ℝ) (b : ℝ) :=
  ∀ R > 1, ∃ α > 0, ∃ x, Robust (routes N f) b α R x

theorem readings_exist (N : Ruler) (hf : Admissible f) (b M R : ℝ) (ha : 0 < α) :
    ∃ z x, TwoReadings (routes N f) b α M R z x := by
  obtain ⟨q,hq⟩ := shop_exists N hf (1/α)
  have e := hq (1/α) (by positivity) le_rfl
  exact ⟨_,_,e _,e _⟩

theorem dispatch (hf : Admissible f) (ha : 0 < α) (hr : 0 ≤ R)
    (he : Settled (routes N f) b α M R)
    (ht : TwoReadings (routes N f) b α M R y x) :
    ∃ T : Journey N P Q x.1, climbsAtMost f T x.2 ∧
      ∀ g, Admissible g → Drift N f g (2*α) → climbsAtMost g T b ∧
        ∀ e, ∀ U : Journey N P Q e, climbsAtMost g U b → x.1 ≤ R*e :=
  real_walk hf (he.result ha hr ht).robust

theorem Reliable.can (hf : Admissible f) (hr : Reliable N f b M) :
    CanApproximate N f b := by
  intro R hR
  obtain ⟨δ,hd,he⟩ := hr R hR
  obtain ⟨z,x,ht⟩ := readings_exist N hf b M R hd
  exact ⟨δ,hd,x,((he δ ⟨hd,le_rfl⟩).result hd (by linarith) ht).robust⟩

theorem CanApproximate.regular (h : CanApproximate N f b) : Regular N f b := by
  intro d hd q hq
  have hmin := (minimum N hd.1).1
  have hp : 0 < d := by linarith
  obtain ⟨α,ha,x,hx,hs,he⟩ := h (q/d) ((one_lt_div hp).mpr hq)
  have hu := he (d,b) hd.1
    (le_add_of_nonneg_right (mul_nonneg ha.le hp.le))
  change x.1 ≤ q/d*d at hu
  rw [div_mul_cancel₀ _ hp.ne'] at hu
  have he' : 0 < x.1 := by linarith [(minimum N hx).1]
  unfold Safe at hs
  exact ⟨x.2,by linarith [mul_pos ha he'],wait_until hx hu le_rfl⟩

theorem upper_gap (hf : Continuous f) (h : shortestR N f b d) (hl : L < d) :
    ∃ a > b, ¬fitsR N f L a := by
  by_contra! hn
  exact hl.not_ge (h.2 _ (close_budget hf hn))

theorem opened (hf : Admissible f) (hm : fitsR N f M b) (ha : 0 < α) :
    ∃ L, Opening (routes N f) b α M L ∧ L ≤ M := by
  obtain ⟨z,_,hz,_⟩ := readings_exist N hf b M 1 ha
  have hc : Possible b α (M,b) :=
    le_add_of_nonneg_right (mul_nonneg ha.le (by linarith [(minimum N hm).1]))
  exact ⟨_,hz.quote,opening_le ha hz.quote hm le_rfl hc⟩

/-- A finite margin on each side suffices. The first score needs to
exclude walks of duration q/R. The second needs a safe walk of duration q. -/
theorem brackets_settle (hf : Admissible f) (hm : fitsR N f M b)
    (hr : 0 < R) (h₁ : fitsR N f q c) (h₂ : ¬fitsR N f (q/R) a)
    (ha : 0 < α) (h₃ : c+α*q ≤ b) (h₄ : b+2*α*M ≤ a) :
    Settled (routes N f) b α M R := by
  obtain ⟨L,hl,hL⟩ := opened hf hm ha
  refine ⟨L,hl,hL,(q,c),h₁,?_,h₃⟩
  change q ≤ R*L
  rw [← div_le_iff₀' hr]
  by_contra! hn
  obtain ⟨z,hz,he⟩ := hl
  obtain ⟨hd,hc⟩ := opening_control ha he
  have hp : 0 ≤ z.1 := by linarith [(minimum N hz.1).1]
  apply h₂
  apply wait_until hz.1 (hd.trans hn.le)
  linarith [mul_le_mul_of_nonneg_left hL ha.le,mul_nonneg ha.le hp]

theorem bracket_tolerance (hf : Admissible f) (hm : fitsR N f M b)
    (hr : 0 < R) (h₁ : fitsR N f q c) (h₂ : ¬fitsR N f (q/R) a)
    (h₃ : c < b) (h₄ : b < a) :
    ∃ δ > 0, ∀ α ∈ Ioc (0:ℝ) δ, Settled (routes N f) b α M R := by
  have hm' : 0 < M := by linarith [(minimum N hm).1]
  have hq' : 0 < q := by linarith [(minimum N h₁).1]
  refine ⟨min ((b-c)/q) ((a-b)/(2*M)),lt_min (div_pos (sub_pos.mpr h₃) hq')
    (div_pos (sub_pos.mpr h₄) (by positivity)),?_⟩
  rintro α ⟨ha,ht⟩
  obtain ⟨j,k⟩ := le_min_iff.mp ht
  exact brackets_settle hf hm hr h₁ h₂ ha (by linarith [(le_div_iff₀ hq').mp j])
    (by linarith [(le_div_iff₀ (by positivity : 0 < 2*M)).mp k])

theorem Regular.reliable (hf : Admissible f) (hm : fitsR N f M b)
    (h : Regular N f b) : Reliable N f b M := by
  intro R hr
  obtain ⟨d,hd⟩ := attained hf.smooth.continuous hm
  have hp : 0 < d := by linarith [(minimum N hd.1).1]
  have hr' : 0 < R := by linarith
  obtain ⟨q,hq,hq'⟩ := exists_between (lt_mul_of_one_lt_left hp hr)
  obtain ⟨c,hc,he⟩ := h d hd q hq
  obtain ⟨a,ha,hu⟩ := upper_gap hf.smooth.continuous hd ((div_lt_iff₀' hr').mpr hq')
  exact bracket_tolerance hf hm hr' he hu hc ha

theorem jump_criterion (hf : Admissible f) (hm : fitsR N f M b) :
    (Regular N f b ↔ Reliable N f b M) ∧ (Regular N f b ↔ CanApproximate N f b) :=
  ⟨⟨fun h => h.reliable hf hm,fun h => (h.can hf).regular⟩,
    ⟨fun h => (h.reliable hf hm).can hf,CanApproximate.regular⟩⟩

end Route
