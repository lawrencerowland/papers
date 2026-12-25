import MountainPasses.Ridge.Saddle.Charts

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

variable {z : ℂ} {d : ℝ}

def width (f : ℝ → ℝ) (z : ℂ) := √(inverse f |S f z| / ‖z‖)

def centre (f : ℝ → ℝ) (z y : ℂ) := unit z + width f z • y

def constraint (f : ℝ → ℝ) (z : ℂ) (p : ℝ × ℂ) :=
  Q f (|S f z| *(1+p.1)) (angular (centre f z p.2)) / ‖z‖^2 - ‖centre f z p.2‖^2

def normal (f : ℝ → ℝ) (z y : ℂ) := S f (z+(‖z‖*width f z) • y)/S f z - 1

abbrev Axis := {z : ℂ // z ≠ 0 ∧ angle z ≤ 1}
abbrev Slope := {z : ℂ // z ≠ 0 ∧ 1 ≤ angle z}

theorem centre_zero (f : ℝ → ℝ) (z : ℂ) : centre f z 0 = unit z := by simp [centre]

theorem centre_scale (hz : z ≠ 0) (y : ℂ) :
    ‖z‖ • centre f z y = z+(‖z‖*width f z) • y := by
  rw [centre,unit,smul_add,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul,smul_smul]

theorem angular_scale {r : ℝ} (hr : r ≠ 0) (z : ℂ) : angular (r • z) = angular z := by
  simp only [angular,angle,direction_smul hr]

theorem width_control (g : FiniteScale f) (hz : z ≠ 0) (hp : 0 < |S f z|) :
    0 < width f z ∧ width f z ≤ 2 ∧ ‖z‖^2 * width f z ^ 4 = A f |S f z| ∧
    |S f z| ≤ 2 * f ‖z‖ * (width f z)^2 := by
  have hr := norm_pos_iff.mpr hz
  have hi := g.inv_pos hp
  have he := g.right hp
  have hx := S_size g hz
  have hu : inverse f |S f z| ≤ 2*‖z‖ := by
    rcases le_total (inverse f |S f z|) ‖z‖ with hl|hl
    · linarith
    apply le_of_mul_le_mul_right _ (g.pos hr)
    have hc := g.chord hr hl
    rw [he] at hc
    linarith [mul_le_mul_of_nonneg_left hx hr.le]
  have hq := div_pos hi hr
  have hs : width f z ^ 2 = inverse f |S f z| / ‖z‖ := Real.sq_sqrt hq.le
  refine ⟨sqrt_pos.mpr hq,?_,?_,?_⟩
  · have hl := (div_le_iff₀ hr).mpr hu
    nlinarith
  · rw [show 4 = 2*2 by rfl,pow_mul,hs,A]; field_simp
  rw [hs,← mul_div_assoc,le_div_iff₀ hr]
  rcases le_total (inverse f |S f z|) ‖z‖ with hl|hl
  · have hh := g.chord hi hl
    rw [he] at hh
    nlinarith [g.pos hr]
  nlinarith [mul_le_mul_of_nonneg_right hl (g.pos hr).le,
    mul_le_mul_of_nonneg_right hx hr.le]

theorem axis_eq (g : FiniteScale f) (i : Axis) :
    0 < |S f i.val| ∧ Q f |S f i.val| (angular (unit i.val)) = ‖i.val‖^2 := by
  rw [unit,angular_scale (inv_ne_zero (norm_ne_zero_iff.mpr i.property.1))]
  exact S_angle g i.property.1 (by linarith [i.property.2])

theorem constraint_jet (g : FiniteScale f) : BoundedJets (fun i : Axis => constraint f i.val) := by
  have hw (i : Axis) := width_control g i.property.1 (axis_eq g i).1
  have hm (i : Axis) := mem_core i.property.1 i.property.2
  have hd : BoundedJets (fun (_ : Axis) (p : ℝ × ℂ) => p.2) :=
    BoundedJets.fixed contDiffAt_snd
  have hv : Zoom (fun i : Axis => width f i.val)
      (fun i (p : ℝ × ℂ) => angular (centre f i.val p.2)) := by
    refine ⟨fun i => (hw i).1,fun i => (hw i).2.1,fun i => ?_,?_⟩
    · change angular (centre f i.val 0) ∈ _
      rw [centre_zero,unit,angular_scale (inv_ne_zero (norm_ne_zero_iff.mpr i.property.1))]
      exact ⟨(angular_range _).1,(angular_range _).2.trans i.property.2⟩
    simp only [Prod.snd_zero,centre_zero]
    exact hd.difference (fun _ => rfl) (fun i => (hw i).1) (fun i => (hw i).2.1)
      core_compact (x := fun i => unit i.val) hm angular_sm
  have ht : BoundedJets (fun (_ : Axis) (p : ℝ × ℂ) => 1+p.1) :=
    BoundedJets.fixed (by fun_prop)
  have hq := zoom_Q g hv (b := fun i => |S f i.val|) (fun i => (axis_eq g i).1)
    ht (fun _ => by simp) (s := fun i => ‖i.val‖^2)
    (fun i => (hw i).2.2.1) (fun i => by simp only [Prod.snd_zero,centre_zero]; exact (axis_eq g i).2)
  have hu := BoundedJets.const (E := ℝ × ℂ) (a := fun i : Axis => unit i.val) (C := 1)
    fun i => (unit_norm i.property.1).le
  have ha := realBound (E := ℝ × ℂ) (x := fun i : Axis => width f i.val)
    (C := 2) (fun i => ⟨(hw i).1.le,(hw i).2.1⟩)
  exact hq.sub ((hu.add (ha.smul hd)).apply (f := fun z : ℂ => ‖z‖^2)
    (contDiff_id.norm_sq (𝕜 := ℝ)))

theorem constraint_d (g : FiniteScale f) (i : Axis) :
    1/2 ≤ fderiv ℝ (constraint f i.val) 0 (1,0) := by
  let z := i.val
  have ht : angular (unit z) < 9 := by
    rw [unit,angular_scale (inv_ne_zero (norm_ne_zero_iff.mpr i.property.1))]
    linarith [(angular_range i.val).2,i.property.2]
  have he := axis_eq g i
  have hd : HasDerivAt (fun t : ℝ => (t,(0:ℂ))) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hf : HasDerivAt (fun t : ℝ => constraint f z (t,0))
      (fderiv ℝ (constraint f z) 0 (1,0)) 0 :=
    (Jet.d ((constraint_jet g).point i)).hasFDerivAt.comp_hasDerivAt (l := constraint f z)
      (l' := fderiv ℝ (constraint f z) 0) 0 hd
  have hh : HasDerivAt (fun t : ℝ => |S f z| * (1+t)) |S f z| 0 :=
    by simpa using (((hasDerivAt_id' (0:ℝ)).const_add 1).const_mul |S f z|)
  have hq := (Jet.d (Q_radial g he.1 ht)).hasDerivAt
  let m := deriv (fun x => Q f x (angular (unit z))) |S f z|
  have hq' : HasDerivAt (fun t => Q f (|S f z| * (1+t)) (angular (unit z))) (m*|S f z|) 0 := by
    have hhq : HasDerivAt (fun x => Q f x (angular (unit z))) m (|S f z| * (1+0)) := by
      simpa only [add_zero,mul_one] using hq
    exact hhq.comp 0 hh
  have hj := (hq'.div_const (‖z‖^2)).sub_const (‖unit z‖^2)
  simp only [constraint,centre_zero] at hf
  rw [hf.unique hj,le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr i.property.1))]
  have hl : Q f |S f z| (angular (unit z))/2 ≤ |S f z| *m := (Q_power g he.1 ht).1
  rw [show Q f |S f z| (angular (unit z)) = ‖z‖^2 from he.2] at hl
  change 1/2*‖z‖^2 ≤ _
  linarith

theorem normal_zero (g : FiniteScale f) (i : Axis) : normal f i.val 0 = 0 := by
  simp [normal,div_self (abs_pos.mp (axis_eq g i).1)]

theorem normal_eq (g : FiniteScale f) (i : Axis) :
    ∀ᶠ y in 𝓝 (0:ℂ), constraint f i.val (normal f i.val y,y) = 0 := by
  let z := i.val
  have hn : z ≠ 0 := i.property.1
  have hp := (axis_eq g i).1
  have hz : S f z ≠ 0 := abs_pos.mp hp
  have ht : angle z < 9 := by linarith [show angle z ≤ 1 from i.property.2]
  have ha : ContinuousAt (fun x => S f x / S f z) z := (S_cont g).continuousAt.div_const _
  have hh : 0 < S f z / S f z := by rw [div_self hz];exact one_pos
  have he : ∀ᶠ x in 𝓝 z, Q f (|S f z| * (S f x/S f z)) (angular x) = ‖x‖^2 := by
    filter_upwards [eventually_ne_nhds hn,(angle_cont hn).preimage_mem_nhds (gt_mem_nhds ht),
      ha.preimage_mem_nhds (lt_mem_nhds hh)] with x hx hu hv
    rw [← abs_of_pos (show 0 < S f x / S f z from hv),← abs_mul,mul_div_cancel₀ _ hz]
    exact (S_angle g hx hu).2
  have hc : Tendsto (fun y : ℂ => ‖z‖ • centre f z y) (𝓝 0) (𝓝 z) := by
    have hh : Continuous (fun y : ℂ => ‖z‖ • centre f z y) := by unfold centre; fun_prop
    simpa only [centre_scale hn,smul_zero,add_zero] using hh.continuousAt (x := 0) |>.tendsto
  filter_upwards [hc.eventually he] with y hy
  rw [angular_scale (norm_ne_zero_iff.mpr hn),norm_smul,Real.norm_of_nonneg (norm_nonneg _),
    mul_pow,centre_scale hn] at hy
  change constraint f z (normal f z y,y) = 0
  simp only [constraint,normal,add_sub_cancel,hy,mul_div_cancel_left₀ _
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)),sub_self]

theorem axial_jets (g : FiniteScale f) : BoundedJets (fun i : Axis => normal f i.val) := by
  apply (constraint_jet g).implicit (constraint_d g) _ (normal_zero g) (normal_eq g)
  intro i
  have hh : ContDiffAt ℝ ∞ (fun y : ℂ => i.val+(‖i.val‖*width f i.val) • y) 0 := by fun_prop
  have ht := (S_sm g (show i.val+(‖i.val‖*width f i.val) • (0:ℂ) ≠ 0 by
    simp [i.property.1])).comp (f := fun y : ℂ => i.val+(‖i.val‖*width f i.val) • y) 0 hh
  exact (ht.div_const _).sub contDiffAt_const

end MountainPasses.Ridge.Sector
