import Water.Wiggle

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.RootRidge
open Paired Paired.Sard

open Last
open Echo

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}

open scoped NNReal
open Thread (step_twice surplus finiteAt compact_lip lip_to_bv move_finite)

def pathMap (p : Plane) : Plane :=
  (west p.1 + S (2*p.1-1) + 4*(1-S (128*p.1-1))*p.2,p.1)

def path (t : ℝ) := pathMap (clock t)
def easting (t : ℝ) := (path t).1

theorem path_lip : ∃ k, LipschitzOnWith k path times := by
  have hs : ContDiff ℝ ∞ pathMap := by unfold pathMap west;fun_prop
  have hc : Convex ℝ frame := by
    rw [← square_eq];exact (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨k,hk⟩ := compact_lip hs frame_compact hc
  exact ⟨_,hk.comp clock_lip clock_inside⟩

theorem left_path (ht : t ≤ 0) : easting t = west (slide t) := by
  have hl : slide t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht (abs_nonneg _)
  simp [easting,path,pathMap,clock,max_eq_right ht,wiggle,
    smoothTransition.zero_of_nonpos (by linarith : 2*slide t-1 ≤ 0)]

theorem right_path (ht : 0 ≤ t) :
    easting t = S (2*slide t-1)+4*(1-S (128*slide t-1))*slide t*sin (phase (slide t)) := by
  have hy : 0 ≤ slide t := mul_nonneg ht (abs_nonneg _)
  have h : slide t = t^2 := by rw [slide,abs_of_nonneg ht,sq]
  have he : phase (slide t) = t⁻¹ := by
    rw [phase,h,sqrt_sq ht]
    by_cases ht' : t = 0
    · simp [ht']
    field_simp
  simp only [easting,path,pathMap,clock,west,max_eq_left ht,
    smoothTransition.zero_of_nonpos (by linarith : -2*slide t ≤ 0),neg_zero,
    zero_add,wiggle,he]
  rw [h]
  ring

theorem root_mid (y : ℝ) :
    centre 98 y = S (2*y-1)+(1-S (128*y-1))*sin (phase y)/16 := by
  rw [centre,wave,gain_one le_rfl,bonus_off le_rfl]
  ring

theorem far_path (ht : 0 ≤ t) (hy : 1/64 ≤ slide t) :
    easting t = centre 98 (slide t) := by
  rw [right_path ht,root_mid,smoothTransition.one_of_one_le (by linarith : 1 ≤ 128*slide t-1)]
  ring

theorem near_path (ht : 0 ≤ t) (hy : slide t ∈ Ioc (0:ℝ) (1/64)) :
    |easting t-centre 98 (slide t)| ≤ 1/16-4*slide t := by
  rw [right_path ht,root_mid]
  set y := slide t
  have he : 0 ≤ 1/16-4*y := by linarith [hy.2]
  have h : 0 ≤ 1-S (128*y-1) := sub_nonneg.mpr (smoothTransition.le_one _)
  rw [show S (2*y-1)+4*(1-S (128*y-1))*y*sin (phase y)-
       (S (2*y-1)+(1-S (128*y-1))*sin (phase y)/16) =
      -((1/16-4*y)*(1-S (128*y-1))*sin (phase y)) by ring,abs_neg,abs_mul,abs_mul,
    abs_of_nonneg he,abs_of_nonneg h]
  exact (mul_le_of_le_one_right (mul_nonneg he h) (abs_sin_le_one _)).trans
    (mul_le_of_le_one_right he (sub_le_self _ (smoothTransition.nonneg _)))

theorem step_band (hy : y ∈ Ioc (0:ℝ) (1/64)) (hd : |x-centre u y| ≤ 1/16-4*y) :
    400 ≤ bank u (x,y) := by
  have hpos := hy.1
  have hd' : |x| ≤ 8/5 := by
    have he : |centre u y| ≤ 1 := (row _ _).symm ▸ east_bdd _ _
    linarith [abs_sub_abs_le_abs_sub x (centre u y)]
  have hw : S (2*y) ≤ bump (x-centre u y) := by
    apply smoothTransition.monotone
    have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hh
    nlinarith [mul_le_mul_of_nonneg_right hy.2 hpos.le]
  rw [bank,right_side _ _ hy.1.le,taper_full hd',one_mul,ground_right hy.1.le,row]
  linarith [step_twice hy,mul_le_mul (surplus hy).1 hw
    (smoothTransition.nonneg (2*y)) ((mul_nonneg (by norm_num) (smoothTransition.nonneg _)).trans
        (surplus hy).1)]

theorem point (ht : t ∈ times) : easting t ∈ strip ∧ 400 ≤ bank 98 (easting t,slide t) := by
  have hh := slide_in ht
  rcases le_or_gt t 0 with h|h
  · rw [left_path h,bank,west_top _
      (show slide t ≤ 0 from mul_nonpos_of_nonpos_of_nonneg h (abs_nonneg _))]
    exact ⟨west_in _,bridge hh⟩
  have hp : 0 < slide t := mul_pos h (abs_pos.mpr h.ne')
  rcases le_total (1/64) (slide t) with he|he
  · rw [far_path h.le he,← row,bank,east_top _ hp.le]
    exact ⟨east_in _ _,bridge hh⟩
  have hi := near_path h.le ⟨hp,he⟩
  refine ⟨?_,step_band ⟨hp,he⟩ hi⟩
  apply abs_le.mp
  have hc : |centre 98 (slide t)| ≤ 1 := by rw [← row];exact east_bdd _ _
  linarith [abs_sub_abs_le_abs_sub (easting t) (centre 98 (slide t))]

theorem finite_unwrapped : finiteAt (bank 98) 400 := by
  obtain ⟨k,hk⟩ := path_lip
  refine ⟨easting,slide,⟨hk.continuousOn.fst,hk.continuousOn.snd,?_,?_,?_,?_,?_⟩,
    fun t ht => (point ht).2,lip_to_bv hk⟩
  · rw [left_path (by norm_num : (-1:ℝ) ≤ 0),show slide (-1) = -1 by norm_num [slide],west_mark]
  · norm_num [slide]
  · rw [far_path zero_le_one (by norm_num [slide]),← row,show slide 1 = 1 by norm_num [slide],
      east_mark]
  · norm_num [slide]
  intro t ht
  have hs := slide_in ht
  exact ⟨(point ht).1,by linarith [hs.1],by linarith [hs.2]⟩

theorem finite_walk : finiteAt (terrain 98) 400 := by
  let W := wrap.thenMap across
  apply move_finite W.flip
  change finiteAt ((bank 98 ∘ W.map) ∘ W.map.symm) 400
  simpa only [Function.comp_assoc,Homeomorph.self_comp_symm,Function.comp_id] using finite_unwrapped

end Water.RootRidge
