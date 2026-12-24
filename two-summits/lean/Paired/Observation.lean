import Paired.Surveys
noncomputable section
open Set TwoSummits Real
namespace Paired.Eye
open Sard
/-! A finite eye at (0,-F,E) facing positive y. For a pixel (u,v), the
point on its ray at depth y is (u*(F+y), y, E+v*(F+y)). We keep all
rays meeting the closed solid below the surface, including tangent rays. -/

def hits (f : Plane → ℝ) (F E : ℝ) (p : ℝ × ℝ) (t : ℝ) : Prop :=
  t ∈ strip ∧ p.1*(F+t) ∈ strip ∧
  E + p.2*(F+t) ≤ f (p.1*(F+t),t)

def picture (f : Plane → ℝ) (F E : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ y, hits f F E p y}

def front (f : Plane → ℝ) (F E : ℝ) (p : ℝ × ℝ) (y : ℝ) : Prop :=
  hits f F E p y ∧ ∀ z < y, ¬hits f F E p z

variable {x y F E u v k z : ℝ} {f g : Plane → ℝ}


/-- Every occupied pixel actually has a unique first contact. -/
theorem first_contact (hf : Continuous f) (F E : ℝ) (p : ℝ × ℝ) :
    p ∈ picture f F E ↔ ∃! t, front f F E p t := by
  constructor
  · rintro ⟨t,ht⟩
    let S := {y | hits f F E p y}
    have hclosed : IsClosed S := by
      let X := fun y : ℝ => p.1*(F+y)
      have hX : Continuous X := by unfold X; fun_prop
      have hh := hf.comp
        (hX.prodMk (show Continuous (id : ℝ → ℝ) from continuous_id))
      have hv : Continuous (fun y : ℝ => E+p.2*(F+y)) := by fun_prop
      have closed : IsClosed strip := isClosed_Icc
      exact closed.inter ((closed.preimage hX).inter (isClosed_le hv hh))
    have hcmp : IsCompact S :=
      (show IsCompact strip from isCompact_Icc).of_isClosed_subset hclosed (fun _ h => h.1)
    obtain ⟨z,hz,hle⟩ := hcmp.exists_isMinOn (show S.Nonempty from ⟨t,ht⟩) continuousOn_id
    have hmin : ∀ u ∈ S, z ≤ u := isMinOn_iff.mp hle
    refine ⟨z, ⟨hz,fun u hu h => (hmin u h).not_gt hu⟩, ?_⟩
    intro w hw
    exact le_antisymm (not_lt.mp (fun h => hw.2 z h hz)) (hmin w hw.1)
  · rintro ⟨t,ht,_⟩
    exact ⟨t,ht.1⟩



def Same (f g : Plane → ℝ) := ∀ F ∈ Icc (3:ℝ) 4, ∀ E : ℝ, E ≤ 800 →
  picture f F E = picture g F E ∧ ∀ p y, front f F E p y ↔ front g F E p y

/-- Where a height has changed, the row is behind the near peak and
low enough for its entire solid to be covered by that peak's row. -/
def Screen (f g : Plane → ℝ) (c : ℝ) :=
  ∀ x ∈ strip, ∀ y ∈ strip, f (x,y) ≠ g (x,y) →
    0 ≤ y ∧ f (x,y) ≤ 800-c*(8+9/10*x^2)

def Near (f : Plane → ℝ) (c : ℝ) :=
  ∀ x : ℝ, |x| ≤ 8/5 → f (x,-1) = 800 - c*(x+1)^2

variable {c : ℝ}

theorem low {h : ℝ} (hx : x ∈ strip) (hk : k ∈ Ioc (0:ℝ) (1/80))
    (hb : h ≤ 800 - 8*(800*k)) :
    filled k 0 h x ≤ 800-800*k*(8+9/10*x^2) := by
  have hf : 0 ≤ 1-k*(x-0)^2 := by
    linarith [cross_factor hx (show |(0:ℝ)| ≤ 1 by norm_num),
      mul_le_mul_of_nonneg_right hk.2 (sq_nonneg (x-0))]
  have hn : 720 ≤ 800-8*(800*k) := by linarith [hk.2]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hf)
    (taper_nonneg x)).trans ?_
  refine (mul_le_of_le_one_left (mul_nonneg (by linarith : 0 ≤ 800-8*(800*k)) hf)
    (show taper x ≤ 1 from smoothTransition.le_one _)).trans ?_
  linarith [mul_le_mul_of_nonneg_right hn (mul_nonneg hk.1.le (sq_nonneg x))]

theorem cover_estimate (hc : 0 < c) (hx : x ∈ strip) (hk : k ∈ Icc (2/5:ℝ) (4/5))
    (hE : E ≤ 800) (hz : z ≤ 800-c*(8+9/10*x^2)) :
    |k*x| ≤ 8/5 ∧ (1-k)*E+k*z < 800-c*(k*x+1)^2 := by
  have h0 : 0 ≤ k := by linarith [hk.1]
  have h1 : 0 ≤ 1-k := by linarith [hk.2]
  constructor
  · rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left hx.1 h0,
      mul_le_mul_of_nonneg_left hx.2 h0,hk.2]
  have hn : 0 ≤ 9/10-k := by linarith [hk.2]
  have ha : (k*x+1)^2 < k*(8+9/10*x^2) := by
    linarith [mul_le_mul_of_nonneg_left hx.2 h0,mul_nonneg (mul_nonneg h0 hn) (sq_nonneg x),hk.1]
  linarith [mul_le_mul_of_nonneg_left hE h1,mul_le_mul_of_nonneg_left hz h0,
    mul_lt_mul_of_pos_left ha hc]

theorem cover (hc : 0 < c) (ha : Screen f g c) (hn : Near f c) (hn' : Near g c)
    (hF : F ∈ Icc (3:ℝ) 4) (hE : E ≤ 800) {p : Plane} (hh : hits f F E p y) :
    hits g F E p y ∨ (-1 < y ∧ hits f F E p (-1) ∧ hits g F E p (-1)) := by
  obtain ⟨hy,hx,hz⟩ := hh
  by_cases heq : f (p.1*(F+y),y) = g (p.1*(F+y),y)
  · exact Or.inl ⟨hy,hx,hz.trans_eq heq⟩
  right
  obtain ⟨hl,hb⟩ := ha _ hx _ hy heq
  have hd : 0 < F+y := by linarith [hF.1]
  let k := (F-1)/(F+y)
  have hk : k ∈ Icc (2/5:ℝ) (4/5) := by
    unfold k
    rw [mem_Icc,le_div_iff₀ hd,div_le_iff₀ hd]
    constructor <;> linarith [hF.1,hF.2,hy.2]
  have hmul : k*(F+y) = F-1 := div_mul_cancel₀ _ hd.ne'
  have he : k*(p.1*(F+y)) = p.1*(F+ -1) := by rw [mul_left_comm,hmul,sub_eq_add_neg]
  have hv : (1-k)*E+k*(E+p.2*(F+y)) = E+p.2*(F+ -1) := by
    linarith [congrArg (p.2 * ·) hmul]
  obtain ⟨hu,hw⟩ := cover_estimate hc hx hk hE (hz.trans hb)
  rw [he] at hu
  rw [he,hv] at hw
  have hx' : p.1*(F+ -1) ∈ strip := by
    have h := abs_le.mp hu
    constructor <;> linarith [h.1,h.2]
  exact ⟨by linarith,⟨by norm_num [strip],hx',hw.le.trans_eq (hn _ hu).symm⟩,
    by norm_num [strip],hx',hw.le.trans_eq (hn' _ hu).symm⟩

theorem keep (hc : 0 < c) (ha : Screen f g c) (hb : Screen g f c) (hn : Near f c)
    (hn' : Near g c) (hF : F ∈ Icc (3:ℝ) 4) (hE : E ≤ 800)
    {p : Plane} (h : front f F E p y) : front g F E p y := by
  constructor
  · rcases cover hc ha hn hn' hF hE h.1 with hh|hh
    · exact hh
    exact (h.2 (-1) hh.1 hh.2.1).elim
  intro z hz hzh
  rcases cover hc hb hn' hn hF hE hzh with hh|hh
  · exact h.2 _ hz hh
  exact h.2 _ (hh.1.trans hz) hh.2.2

theorem same (hf : Continuous f) (hg : Continuous g) (hc : 0 < c)
    (ha : Screen f g c) (hb : Screen g f c) (hn : Near f c) (hn' : Near g c) :
    Same f g := by
  intro F hF E hE
  have he (p y) : front f F E p y ↔ front g F E p y :=
    ⟨keep hc ha hb hn hn' hF hE,keep hc hb ha hn' hn hF hE⟩
  refine ⟨?_,he⟩
  ext p
  rw [first_contact hf,first_contact hg]
  simp only [he]
end Paired.Eye
