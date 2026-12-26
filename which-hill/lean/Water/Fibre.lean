import Water.Cord

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water
open Paired Paired.Sard Last

namespace RowLaw
variable {u v : RowLaw} {x y z : ℝ}

open Wrap Spiral

def terrain (u : RowLaw) := (bank u ∘ across.map) ∘ wrap.map

theorem actual (u : RowLaw) : Admissible (terrain u) :=
  wrap.admissible (across.admissible (valid u))

theorem fixed_pass (u : RowLaw) : link (terrain u) 400 ∧ bestPass (terrain u) = 400 := by
  refine ⟨move_link wrap (move_link across (no_gap _)),?_⟩
  rw [terrain,bestPass,move_floors,move_floors]
  exact same_pass _

theorem fibre (u : RowLaw) (x y : ℝ) : terrain u (x,y) = Last.hill (u.setting x) (x,y) := by
  let z : ℂ := ⟨x,y⟩
  let a := u.setting ((band 0).turn z).re
  have he : terrain u (x,y) = profile3D (Last.hill a) z := by
    change bank u (across.map (atBand 0 (xy z))) = _
    rw [atBand_eq,xy.symm_apply_apply,read_hill]
    rfl
  rw [he]
  change profile3D (Last.hill a) z = profile3D (Last.hill (u.setting z.re)) z
  by_contra hn
  have hs := (limited hn).1
  unfold a at hn
  rw [fixed (show ‖z‖ ≤ 69/200 by linarith)] at hn
  exact hn rfl

theorem measures (u v : RowLaw) : Columns (terrain u) (terrain v) := by
  intro x hx E hE
  have h (a : RowLaw) : column (terrain a) x = column (Last.hill (a.setting x)) x :=
    funext (fibre a x)
  rw [h,h]
  exact preserved (u.setting x) (v.setting x) x hx E hE

theorem image_at (u : RowLaw) (p : ℂ) :
    profile3D (terrain u) p = profile3D (Last.hill (u.setting p.re)) p :=
  fibre u _ _

theorem screened (u v : RowLaw) :
    Shield box 800 1 (profile3D (terrain u)) (profile3D (terrain v)) := by
  refine ⟨zero_lt_one,?_⟩
  intro p _ he
  rw [image_at,image_at] at he
  obtain ⟨hp,hg⟩ := limited he
  obtain ⟨hx,hy⟩ := small_bend hg
  have hl : p.re ∈ strip := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hm (w : RowLaw) : profile3D (terrain w) p ≤ 600 := by
    rw [image_at,small_transfer _ hp]
    exact (below _ _ hl).trans (low_crest hy)
  apply (band 0).blocks (v := (1:ℂ)) (H₀ := 700)
    (by simp;linarith) norm_one _ zero_lt_one (max_le (hm u) (hm v))
  · intro q hq t ht hh
    simp only [band_c,hub,sub_zero,band_q] at hh
    linarith [half_way hp hq ht hh]
  · intro w hw hw'
    simp only [band_c,hub,sub_zero,band_p,band_q,zero_add,mul_one] at hw hw'
    rw [image_at,image_at,read_hill,read_hill,hw',Complex.ofReal_im,Complex.ofReal_re,
      (spoke _ hw).1,(spoke _ hw).1,band_q]
    exact ⟨rfl,(spoke 0 hw).2,by linarith [(spoke 0 hw).2]⟩
  intro w hw
  simp only [band_c,hub,sub_zero,band_q] at hw
  exact inside_box (by linarith)


theorem views (u v : RowLaw) :
    SameImages box 800 1 (profile3D (terrain u)) (profile3D (terrain v)) := by
  have ht (w : RowLaw) (z : ℂ) (hz : z ∈ box) : 0 ≤ profile3D (terrain w) z := by
    by_cases hi : xy z ∈ Sard.inner
    · exact ((actual w).pos _ hi).le
    exact ((actual w).rim _ hz hi).ge
  exact (screened u v).images box_convex box_bound (ht u) (ht v)

theorem records (u v : RowLaw) : same (terrain u) (terrain v) :=
  ⟨(measures u v).law (actual u).smooth.continuous (actual v).smooth.continuous,
   measures u v,views u v⟩


end RowLaw
end Water

namespace Water.Thread
open Paired Paired.Sard

open Last

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

open Wrap Spiral

def terrain (u : ℝ) := (bank u ∘ across.map) ∘ wrap.map

def rule (u : ℝ) : RowLaw :=
  ⟨setting u,centre u,row u,fun _ h => centre_limit u h,smooth u⟩

theorem valid (u : ℝ) : Admissible (bank u) := (rule u).valid
theorem actual (u : ℝ) : Admissible (terrain u) := (rule u).actual
theorem fixed_pass (u : ℝ) : link (terrain u) 400 ∧ bestPass (terrain u) = 400 :=
  (rule u).fixed_pass

theorem motion : ContDiff ℝ ∞ (fun p : ℝ × Plane => terrain p.1 p.2) := by
  have hh : ContDiff ℝ ∞ (fun p : ℝ × Plane => (p.1,across.map (wrap.map p.2))) :=
    contDiff_fst.prodMk (across.smooth.comp (wrap.smooth.comp contDiff_snd))
  have h := Thread.joint.comp hh
  exact h

theorem fibre (u x y : ℝ) : terrain u (x,y) = Last.hill (setting u x) (x,y) :=
  (rule u).fibre x y

theorem records (u v : ℝ) : same (terrain u) (terrain v) := (rule u).records (rule v)

theorem still {u : ℝ} (hu : u ≤ 99) : terrain u = Last.hill 0 := by
  funext p
  change terrain u (p.1,p.2) = _
  rw [fibre]
  simp only [setting,wave,gain,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu),
    zero_mul,arcsin_zero]

theorem full_swing {u : ℝ} (hu : 100 ≤ u) : terrain u = Last.hill u := by
  have he : bank u = raw u := by
    funext p
    rw [formula,raw,centre,east,wave,gain,
      smoothTransition.one_of_one_le (show 1 ≤ u-99 by linarith),one_mul]
  rw [terrain,he,Last.hill]

end Water.Thread
