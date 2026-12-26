import Water.Rails

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Wrap
open Paired Paired.Sard Paired.Layout

/-! The pass spectrum with complete silhouette data from outside the
square. Depth data are included through summit height and on all
sufficiently shallow rays. Ground area here is ordinary map area. -/

open Spiral
open Hills (Ray)

def profile3D (f : Plane → ℝ) (z : ℂ) := f (xy z)

def pointAt (c : ℂ) (e : ℝ) (p : Plane) : Ray :=
  ⟨c,e,xy.symm p-c,800-e⟩

theorem visible_top {f : Plane → ℝ} (hf : Admissible f) {c : ℂ}
    (hc : c.re ≠ c.im) {e : ℝ} (he : 800 ≤ e) {p : Plane}
    (hp : p = (-1,-1) ∨ p = (1,1)) :
    nearest box (profile3D f) (pointAt c e p) 1 := by
  have hh : f p = 800 := by rcases hp with rfl|rfl;exact hf.left;exact hf.right
  have hz : p ∈ frame := by rcases hp with rfl|rfl <;> norm_num [frame,Prod.le_def]
  have hxy : p.1 = p.2 := by rcases hp with rfl|rfl <;> rfl
  refine ⟨zero_le_one,?_,?_⟩
  · have hx : (pointAt c e p).xy 1 = xy.symm p := by simp [pointAt,Hills.Ray.xy]
    have hy : (pointAt c e p).height 1 = 800 := by simp [pointAt,Hills.Ray.height]
    rw [contact,hx,hy,box,mem_preimage,profile3D,xy.apply_symm_apply]
    exact ⟨hz,by norm_num,hh.ge⟩
  intro t ht h
  let z := (pointAt c e p).xy t
  have hg : 800 ≤ (pointAt c e p).height t := by
    simp only [pointAt,Hills.Ray.height]
    nlinarith [ht.2]
  have hframe : xy z ∈ frame := h.1
  have heq := (hf.ceiling _ hframe).2 ((hf.ceiling _ hframe).1.antisymm (hg.trans h.2.2))
  have hdiag : z.re = z.im := by
    change (xy z).1 = (xy z).2
    rcases heq with hu|hu <;> rw [hu]
  have ht' : z.re-z.im = (1-t)*(c.re-c.im) := by
    simp [z,pointAt,Hills.Ray.xy,Complex.real_smul,xy,hxy]
    ring
  exact mul_ne_zero (sub_pos.mpr ht.2).ne' (sub_ne_zero.mpr hc)
    (ht'.symm.trans (sub_eq_zero.mpr hdiag))

/-- Exactly the allowed passes, already forced by the height law.
All listed observations agree simultaneously for one family. -/
def Around (S : Set ℝ) (μ : Measure ℝ) :=
  choices μ = S ∧ ∃ k : ℝ, 0 < k ∧ ∃ F : S → Plane → ℝ,
    (∀ s, Admissible (F s) ∧ Measure.map (F s) ground = μ ∧ bestPass (F s) = s.val ∧
      s.val ∈ floors (F s) ∧ Budgets (F s) s.val) ∧
    ∀ s v, Columns (F s) (F v) ∧
      SameImages box 800 k (profile3D (F s)) (profile3D (F v))

theorem realise_around {S : Set ℝ} (h : Thin S) : ∃ μ, Around S μ := by
  obtain ⟨B⟩ := exists_layout h
  let u : S := ⟨B.M,B.top.1⟩
  let F (s : S) := bent B s twist
  let μ := Measure.map (F u) ground
  have hF (s : S) : Admissible (F s) := bent_ok B s twist
  have law (s : S) : Measure.map (F s) ground = μ :=
    (bent_columns B s u twist_core).law (hF s).smooth.continuous (hF u).smooth.continuous
  refine ⟨μ,Subset.antisymm (bent_exclude B u twist) ?_,margin B,gap B,F,?_,?_⟩
  · intro x hx
    exact ⟨F ⟨x,hx⟩,hF _,law _,bent_pass B _ twist⟩
  · intro s
    exact ⟨hF s,law s,bent_pass B s twist,(floors_iff B s twist _).mpr le_rfl,
      bent_descent B s twist⟩
  exact fun s v => ⟨bent_columns B s v twist_core,common_images B s v⟩

theorem all_directions_inverse :
    (∀ μ, BoxZero (choices μ)) ∧
    (∀ S : Set ℝ, IsCompact S → S.Nonempty → S ⊆ Ioo (0:ℝ) 800 → BoxZero S →
      ∃ μ, Around S μ) :=
  ⟨choices_box,fun _ hc hn hb hs => realise_around ⟨hc,hn,hb,hs⟩⟩

theorem uncountably_many :
    ∃ μ, Around digitSet μ ∧ ¬(choices μ).Countable ∧
      ∀ a b, Icc a b ⊆ choices μ → b ≤ a := by
  have hi : digitSet ⊆ Ioo (0:ℝ) 800 := by
    intro y hy
    have he := digit_range hy
    exact ⟨by linarith [he.1],by linarith [he.2]⟩
  obtain ⟨μ,h⟩ := realise_around (S := digitSet) ⟨digit_compact,range_nonempty _,hi,digit_box⟩
  exact ⟨μ,h,by rw [h.1];exact digit_uncountable,fun _ _ => no_interval μ⟩


theorem finite_passes {S : Set ℝ} (hf : S.Finite) (hne : S.Nonempty)
    (hb : S ⊆ Ioo (0:ℝ) 800) : ∃ μ, Around S μ := by
  apply all_directions_inverse.2 S hf.isCompact hne hb
  intro k
  refine ⟨(hf.toFinset.card:ℝ)^k,?_⟩
  intro r hr hr'
  exact ⟨hf.toFinset,mul_le_of_le_one_right (by positivity) hr',
    fun x hx => ⟨x,hf.mem_toFinset.mpr hx,le_rfl,le_add_of_nonneg_right hr.le⟩⟩

theorem two_choices {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 800) (hb : b ∈ Ioo (0:ℝ) 800) :
    ∃ μ, Around {a,b} μ := by
  apply finite_passes (by simp) (by simp)
  rintro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|h
  · exact ha
  rwa [Set.mem_singleton_iff.mp h]

/-- Same numbers as the earlier two-summit illustration, now with
every external silhouette, summit-level depth images, and exactly
these two possibilities for the crossing. A different terrain. -/
theorem example_360_710 :
    ∃ μ, Around {360,710} μ := two_choices (by norm_num) (by norm_num)

end Water.Wrap
