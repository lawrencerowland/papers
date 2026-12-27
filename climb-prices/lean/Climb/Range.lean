import Climb.Unseen
noncomputable section
open Set Metric Filter Topology MeasureTheory Real TwoSummits
open scoped ContDiff ENNReal NNReal
open Paired Paired.Sard
open Water Water.Detour Detours
open Detours.Descent (fits Can fits_iff Account)
namespace Climb.Ring


variable {x y t η u : ℝ} {i b : Bool} {k : ℕ}
variable {s t₀ a d c : ℝ} {T : Trip frame P Q d}

def observations (f g : Plane → ℝ) : Prop :=
  Admissible f ∧ Admissible g ∧ bestPass f = 400 ∧ bestPass g = 400 ∧
  Measure.map f ground = Measure.map g ground ∧ Columns f g ∧
  Spiral.SameImages Wrap.box 800 1 (Wrap.profile3D f) (Wrap.profile3D g) ∧
  (∀ p, min (f p) 400 = min (g p) 400) ∧ (∀ a ≤ 400, dry f a = dry g a)

def paired (f g : Plane → ℝ) : Prop :=
  observations f g ∧ shares f g ∧ (∃ M, fits f M 400 ∧ fits g M 400)

theorem all_equal (he : Small η) (hk : Narrow η k) : paired (land k η false) (land k η true) :=
  ⟨⟨admissible he k false,admissible he k true,pass he k false,pass he k true,
    law k η false,columns k η false,images he k false true,clip_same he k false true,
    fun _ ha => dry_same he k false true ha⟩,choices he hk false true,
    _,common_walk k he false,common_walk k he true⟩

theorem choose_bends {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 0.001) :
    ∃ n : ℕ, Narrow (ε/40) (n+1) ∧ 0.05/ε ≤ 0.7*(n:ℝ) := by
  let n := ⌈1/(14*ε)⌉₊
  have h := hε.1
  have h₁ : 1/(14*ε) ≤ n := Nat.le_ceil _
  have h₂ : (n:ℝ) < 1/(14*ε)+1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ := (div_le_iff₀ (by positivity : 0 < 14*ε)).mp h₁
  have h₄ := (lt_div_iff₀ (by positivity : 0 < 14*ε)).mp
    (show (n:ℝ)-1 < 1/(14*ε) by linarith)
  refine ⟨n,?_,(div_le_iff₀ h).mpr (by linarith)⟩
  unfold Narrow
  rw [Nat.cast_succ]
  linarith [hε.2]

theorem robust {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 0.001) :
    ∃ f g, paired f g ∧ (∀ p, |f p-g p| ≤ 2.5*ε) ∧
      ∀ b ∈ Icc 412 (412+ε), ∃ d e, shortest f b d ∧ shortest g b e ∧
        d ≤ 8.2 ∧ 0.05/ε ≤ e := by
  obtain ⟨n,hn,hl⟩ := choose_bends hε
  have he : Small (ε/40) := ⟨by linarith [hε.1],by linarith [hε.2]⟩
  refine ⟨_,_,all_equal he hn,fun p => ?_,?_⟩
  · linarith [small_change he (n+1) false true p]
  intro b hb
  obtain ⟨d,e,hd,he',hd',he''⟩ := gap_at he n hb.1 (by linarith [hb.2,hε.1])
  exact ⟨d,e,hd,he',hd',hl.trans he''⟩

theorem unbounded {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ f g, paired f g ∧ (∀ p, |f p-g p| < δ) ∧
      ∃ d e, shortest f 412 d ∧ shortest g 412 e ∧ d ≤ 8.2 ∧ K*d < e := by
  obtain ⟨ε,hε,hε'⟩ := exists_between (show 0 < min (0.001:ℝ) (min (δ/3) (0.05/(9*K)))
    from lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hε'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  obtain ⟨f,g,hp,hh,hu⟩ := robust (show ε ∈ Ioc (0:ℝ) 0.001 from ⟨hε,h₁.le⟩)
  obtain ⟨d,e,hd,he,hd',he'⟩ := hu 412 ⟨le_rfl,by linarith⟩
  have hk := (lt_div_iff₀ (by positivity : 0 < 9*K)).mp h₄
  refine ⟨f,g,hp,fun p => (hh p).trans_lt (by linarith),d,e,hd,he,hd',?_⟩
  exact lt_of_lt_of_le (show K*d < 0.05/ε from lt_trans
    (by nlinarith : K*d < 9*K) ((lt_div_iff₀ hε).mpr (by linarith))) he'

theorem sharp_upper {f g : Plane → ℝ} (h : paired f g) (hf : fits f d 412)
    (hd : d ≤ 8.2) {ε : ℝ} (he : 0 < ε) :
    ∃ e, shortest g (412+ε) e ∧ e ≤ 8.2+50.4/ε := by
  obtain ⟨e,hh,hl⟩ := slack h.1.2.1 h.1.2.2.2.1 h.2.1 hf he
  exact ⟨e,hh,hl.trans (add_le_add hd (div_le_div_of_nonneg_right (by linarith) he.le))⟩

end Climb.Ring
