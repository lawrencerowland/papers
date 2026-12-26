import Water.Hidden

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses
open scoped ContDiff
open Probe
namespace Hills

/-! The same outline in a cone of directions and identical first contacts
for a range of perspective cameras. The observation is of the solid
between the base plane and the graph, including its boundary. -/

def picture (f : ℂ → ℝ) (p b : ℝ) : Set ℝ :=
  {h | ∃ z ∈ disc, z.im = b + p*z.re ∧ h ≤ f z}

def skyline (f : ℂ → ℝ) (p b : ℝ) := sSup (picture f p b)
def solid (f : ℂ → ℝ) (z : ℂ) (h : ℝ) := z ∈ disc ∧ 0 ≤ h ∧ h ≤ f z

structure Ray where
  c : ℂ
  e : ℝ
  v : ℂ
  q : ℝ

def Ray.ok (r : Ray) := 8 ≤ |r.c.re| ∧ |r.c.im| ≤ 1/4 ∧ 0 ≤ r.e ∧ r.e ≤ 2
def Ray.xy (r : Ray) (t : ℝ) := r.c + t • r.v
def Ray.height (r : Ray) (t : ℝ) := r.e + t*r.q

def hit (f : ℂ → ℝ) (r : Ray) (t : ℝ) := solid f (r.xy t) (r.height t)
def first (f : ℂ → ℝ) (r : Ray) (t : ℝ) :=
  0 ≤ t ∧ hit f r t ∧ ∀ s ∈ Ico (0:ℝ) t, ¬hit f r s
def miss (f : ℂ → ℝ) (r : Ray) := ∀ t : ℝ, 0 ≤ t → ¬hit f r t

structure CommonView (f g : ℂ → ℝ) : Prop where
  profile : ∀ p b : ℝ, |p| ≤ 1/10 → picture f p b = picture g p b
  front : ∀ r : Ray, r.ok → ∀ t : ℝ, first f r t ↔ first g r t
  misses : ∀ r : Ray, r.ok → (miss f r ↔ miss g r)

/-- A screen of height 11/12 suffices. Only the changed heights and
their positions are restricted. The other slopes may be arbitrary. -/
def wall (f : ℂ → ℝ) :=
  ∀ z : ℂ, |z.re| = 1/2 → |z.im| ≤ 1/4 → 11/12 ≤ f z

structure Covered (f g : ℂ → ℝ) : Prop where
  left : wall f
  right : wall g
  changes : ∀ z ∈ disc, f z ≠ g z → |z.re| ≤ 1/8 ∧ |z.im| ≤ 1/6 ∧
    f z ≤ 3/4 ∧ g z ≤ 3/4

variable {f g : ℂ → ℝ} {r : Ray} {x y p b t : ℝ} {z : ℂ}

theorem Covered.symm (hc : Covered f g) : Covered g f := by
  refine ⟨hc.right,hc.left,?_⟩
  intro z hz he
  obtain ⟨a,b,c,d⟩ := hc.changes z hz he.symm
  exact ⟨a,b,d,c⟩

theorem wall_disc (hx : |z.re| = 1/2) (hy : |z.im| ≤ 1/4) : z ∈ disc := by
  have hx2 : z.re^2 = 1/4 := by rw [← sq_abs,hx]; norm_num
  have hy2 : z.im^2 ≤ 1/16 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg z.im]
  rw [disc,mem_closedBall,dist_zero_right]
  nlinarith [norm_formula z]

theorem Covered.outline (hc : Covered f g) (hp : |p| ≤ 1/10) (b : ℝ) :
    picture f p b ⊆ picture g p b := by
  rintro h ⟨z,hz,he,hf⟩
  by_cases hfg : f z = g z
  · exact ⟨z,hz,he,hf.trans_eq hfg⟩
  obtain ⟨hx,hy,hf',_⟩ := hc.changes z hz hfg
  let w : ℂ := ⟨1/2,b+p*(1/2)⟩
  have hu : |w.re| = 1/2 := by norm_num [w]
  have hv : |w.im| ≤ 1/4 := by
    have h1 : w.im = z.im + p*(1/2-z.re) := by
      rw [he]; change b+p*(1/2) = _; ring
    rw [h1]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have h2 : |1/2-z.re| ≤ 5/8 := by
      rw [abs_le]; rw [abs_le] at hx
      constructor <;> linarith
    nlinarith [abs_nonneg p]
  exact ⟨w,wall_disc hu hv,rfl,by linarith [hc.right w hu hv]⟩

theorem wall_fraction_left (hx : |x| ≤ 1/8) (hy : y ≤ -8) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 5/63 ∧ (1-a)*x + a*y = -1/2 := by
  rw [abs_le] at hx
  have hd : 0 < x-y := by linarith
  refine ⟨(x+1/2)/(x-y),div_pos (by linarith) hd,?_,?_⟩
  · rw [div_le_iff₀ hd]; linarith
  field_simp
  ring

theorem wall_fraction (hx : |x| ≤ 1/8) (hy : 8 ≤ |y|) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 5/63 ∧ |(1-a)*x + a*y| = 1/2 := by
  rcases le_abs.mp hy with h|h
  · obtain ⟨a,ha,hb,hc⟩ := wall_fraction_left
      (show |-x| ≤ 1/8 by simpa using hx) (show -y ≤ -8 by linarith)
    exact ⟨a,ha,hb,by rw [show (1-a)*x+a*y=1/2 by linarith]; norm_num⟩
  obtain ⟨a,ha,hb,hc⟩ := wall_fraction_left hx (show y ≤ -8 by linarith)
  exact ⟨a,ha,hb,by rw [hc]; norm_num⟩

theorem Ray.real_part (r : Ray) (t a : ℝ) :
    (r.xy ((1-a)*t)).re = (1-a)*(r.xy t).re + a*r.c.re := by
  simp [Ray.xy,Complex.real_smul]
  ring

theorem Ray.imag_part (r : Ray) (t a : ℝ) :
    (r.xy ((1-a)*t)).im = (1-a)*(r.xy t).im + a*r.c.im := by
  simp [Ray.xy,Complex.real_smul]
  ring

theorem Ray.altitude (r : Ray) (t a : ℝ) :
    r.height ((1-a)*t) = (1-a)*r.height t + a*r.e := by
  unfold Ray.height; ring


/-- A hit on a changed column is preceded by a hit on the common screen. -/
theorem Covered.earlier (hc : Covered f g) (hr : r.ok) (ht : 0 ≤ t)
    (hf : hit f r t) (hg : ¬hit g r t) :
    ∃ s ∈ Ico (0:ℝ) t, hit f r s ∧ hit g r s := by
  obtain ⟨h1,h2,h3⟩ := hf
  have hd : f (r.xy t) ≠ g (r.xy t) :=
    fun he => hg ⟨h1,h2,h3.trans_eq he⟩
  obtain ⟨hx,hy,hf',_⟩ := hc.changes _ h1 hd
  obtain ⟨hc1,hc2,hc3,hc4⟩ := hr
  have ht' : 0 < t := by
    apply ht.lt_of_ne
    intro he
    rw [← he] at hx
    simp only [Ray.xy,zero_smul,add_zero] at hx
    linarith
  obtain ⟨a,ha,hb,hc'⟩ := wall_fraction hx hc1
  have ha' : 0 ≤ 1-a := by linarith
  let s := (1-a)*t
  have hu : |(r.xy s).re| = 1/2 := by unfold s; rw [r.real_part]; exact hc'
  have hv : |(r.xy s).im| ≤ 1/4 := by
    unfold s
    rw [r.imag_part]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha',abs_of_pos ha]
    linarith [mul_le_mul_of_nonneg_left hy ha',mul_le_mul_of_nonneg_left hc2 ha.le]
  have hw : 0 ≤ r.height s ∧ r.height s ≤ 11/12 := by
    unfold s
    rw [r.altitude]
    refine ⟨add_nonneg (mul_nonneg ha' h2) (mul_nonneg ha.le hc3),?_⟩
    linarith [mul_le_mul_of_nonneg_left (h3.trans hf') ha',
      mul_le_mul_of_nonneg_left hc4 ha.le]
  refine ⟨s,⟨mul_nonneg ha' ht,?_⟩,⟨wall_disc hu hv,hw.1,hw.2.trans (hc.left _ hu hv)⟩,
    ⟨wall_disc hu hv,hw.1,hw.2.trans (hc.right _ hu hv)⟩⟩
  exact mul_lt_of_lt_one_left ht' (by linarith)

theorem Covered.first (hc : Covered f g) (hr : r.ok) (hf : first f r t) :
    first g r t := by
  obtain ⟨ht,hf,hn⟩ := hf
  refine ⟨ht,?_,?_⟩
  · by_contra no
    obtain ⟨s,hs,hf',_⟩ := hc.earlier hr ht hf no
    exact hn s hs hf'
  intro s hs hg
  obtain ⟨u,hu,_,hf'⟩ := hc.symm.earlier hr hs.1 hg (hn s hs)
  exact hn u ⟨hu.1,hu.2.trans hs.2⟩ hf'

theorem Covered.miss (hc : Covered f g) (hr : r.ok) (hf : miss f r) : miss g r := by
  intro t ht hg
  obtain ⟨s,hs,_,hf'⟩ := hc.symm.earlier hr ht hg (hf t ht)
  exact hf s hs.1 hf'

theorem Covered.common (hc : Covered f g) : CommonView f g :=
  ⟨fun _ b hp => (hc.outline hp b).antisymm (hc.symm.outline hp b),
    fun _ hr _ => ⟨hc.first hr,hc.symm.first hr⟩,
    fun _ hr => ⟨hc.miss hr,hc.symm.miss hr⟩⟩

theorem CommonView.skyline_eq (hc : CommonView f g) (hp : |p| ≤ 1/10) (b : ℝ) :
    skyline f p b = skyline g p b := congrArg sSup (hc.profile p b hp)

variable {u v : ℂ → ℝ} {σ : ℝ → ℝ}

theorem Tiny.wall (hu : Tiny σ u) : wall (land u) := by
  intro z hx hy
  have hn : 1/32 ≤ ‖z‖ := by linarith [Complex.abs_re_le_norm z]
  have hx2 : z.re^2 = 1/4 := by rw [← sq_abs,hx]; norm_num
  have hy2 : z.im^2 ≤ 1/16 := by rw [← sq_abs]; nlinarith [abs_nonneg z.im]
  rw [hu.land_out hn,base,den,hx2]
  norm_num
  linarith

theorem Tiny.covered (hu : Tiny σ u) (hv : Tiny σ v) : Covered (land u) (land v) := by
  refine ⟨hu.wall,hv.wall,?_⟩
  intro z _ hn
  have h : ‖z‖ ≤ 1/32 := le_of_not_gt fun hl =>
    hn ((hu.land_out hl.le).trans (hv.land_out hl.le).symm)
  refine ⟨by linarith [Complex.abs_re_le_norm z],by linarith [Complex.abs_im_le_norm z],
    by linarith [(hu.small h).2],by linarith [(hv.small h).2]⟩

theorem Tiny.views (hu : Tiny σ u) (hv : Tiny σ v) : CommonView (land u) (land v) :=
  (hu.covered hv).common


def aim (c : ℂ) (e : ℝ) (z : ℂ) : Ray := ⟨c,e,z-c,1-e⟩

/-- Both peaks are genuinely in view from off-axis cameras at or above
summit height. An empty view cannot explain agreement of the two scenes. -/
theorem Tiny.visible (hu : Tiny σ u) {c : ℂ} {e : ℝ}
    (hc : c.im ≠ 0) (he : 1 ≤ e) (hz : z = peak ∨ z = -peak) :
    first (land u) (aim c e z) 1 := by
  have hd : z ∈ disc := inside_subset (by
    rcases hz with rfl|rfl
    · exact peak_inside.1
    exact peak_inside.2)
  have hi : z.im = 0 := by rcases hz with rfl|rfl <;> simp
  refine ⟨zero_le_one,?_,?_⟩
  · have hx : (aim c e z).xy 1 = z := by simp [aim,Ray.xy]
    have hy : (aim c e z).height 1 = 1 := by simp [aim,Ray.height]
    rw [hit,hx,hy]
    exact ⟨hd,zero_le_one,((hu.peaks _).2.mpr hz).ge⟩
  intro t ht hh
  have hg : 1 ≤ (aim c e z).height t := by
    simp only [Ray.height,aim]
    nlinarith [ht.2]
  have heq := le_antisymm (hu.peaks _).1 (hg.trans hh.2.2)
  have hn : ((aim c e z).xy t).im ≠ 0 := by
    have he' : ((aim c e z).xy t).im = (1-t)*c.im := by
      simp [aim,Ray.xy,Complex.real_smul,hi]
      ring
    rw [he']
    exact mul_ne_zero (sub_pos.mpr ht.2).ne' hc
  rcases (hu.peaks _).2.mp heq with h|h <;> simp [h] at hn

theorem Tiny.project (hu : Tiny σ u) (p : ℝ) (hz : z = peak ∨ z = -peak) :
    IsGreatest (picture (land u) p (-p*z.re)) 1 := by
  have hi : z.im = 0 := by rcases hz with rfl|rfl <;> simp
  have hd : z ∈ disc := inside_subset (by
    rcases hz with rfl|rfl
    · exact peak_inside.1
    exact peak_inside.2)
  refine ⟨⟨z,hd,by rw [hi]; ring,((hu.peaks _).2.mpr hz).ge⟩,?_⟩
  rintro _ ⟨w,_,_,hw⟩
  exact hw.trans (hu.peaks w).1

theorem distinct_projections (hp : p ≠ 0) : -p*peak.re ≠ -p*(-peak).re := by
  simp only [peak_re,Complex.neg_re]
  intro he
  exact hp (by linarith)

end Hills
end Water
